//! Counts the rows of `benches/icount.rs` with several forms of `src/list/walk.rs`. Only for a look.

use std::process::Command;

const SCRIPT: &str = r#"
set -e
sudo apt-get update -qq > /dev/null
sudo apt-get install -y -qq --no-install-recommends valgrind > /dev/null
export CARGO_PROFILE_BENCH_CODEGEN_UNITS=1 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=/tmp/variants
export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C llvm-args=-align-all-functions=6 -C symbol-mangling-version=v0 --remap-path-prefix=$PWD=/src"
unset RUSTFLAGS
for form in $FORMS; do
  cp "tests/walks/$form.rs" src/list/walk.rs
  touch src/lib.rs
  program=$(cargo bench -q --target x86_64-unknown-linux-gnu --bench icount --all-features --no-run --message-format=json 2> "/tmp/$form.err" \
    | grep '"name":"icount"' | sed -n 's/.*"executable":"\([^"]*\)".*/\1/p' | tail -1) || true
  if [ -n "$program" ]; then
    cp "$program" "/tmp/icount-$form"
    "/tmp/icount-$form" --check > /dev/null
    cargo build -q --profile bench --target x86_64-unknown-linux-gnu --example panicky --all-features
    cp /tmp/variants/x86_64-unknown-linux-gnu/release/examples/panicky "/tmp/panicky-$form"
  else
    echo "FAILED $form"; tail -60 "/tmp/$form.err"
  fi
done
count() {
  for k in 000016 000032; do
    valgrind --tool=callgrind --callgrind-out-file="/tmp/cg-$1-$2-$k" "/tmp/$3-$1" "$2" "$k" > /dev/null 2>&1
  done
  a=$(sed -n 's/^totals: *\([0-9]*\).*/\1/p' "/tmp/cg-$1-$2-000016")
  b=$(sed -n 's/^totals: *\([0-9]*\).*/\1/p' "/tmp/cg-$1-$2-000032")
  echo "ROW $1 $2 $(( (b - a) / 16 ))"
}
export -f count
for form in $FORMS; do
  [ -x "/tmp/icount-$form" ] || continue
  "/tmp/icount-$form" --list | grep -E "$ROWS" | sed "s/.*/$form & icount/"
  for map in by with until; do for way in iter back range range_back; do echo "$form $map-$way panicky"; done; done
done | xargs -P 4 -n 3 bash -c 'count "$0" "$1" "$2"'
for form in $LOOKFORMS; do
  [ -x "/tmp/icount-$form" ] || continue
  objdump -d -C --no-show-raw-insn "/tmp/icount-$form" | awk '/^[0-9a-f]+ </ { keep = /list_read|list_sum|Walk|Entries|skl_range/ } keep' | gzip -9 | base64 -w 4000 | sed "s/^/CODE $form /"
  for case in $LOOK; do
    valgrind --tool=callgrind --dump-instr=yes --compress-strings=no --compress-pos=no --callgrind-out-file=/tmp/cg "/tmp/icount-$form" "$case" 16 > /dev/null 2>&1
    gzip -9 < /tmp/cg | base64 -w 4000 | sed "s/^/COUNT $form $case /"
  done
done
"#;

#[test]
fn counts_the_forms() {
  let done = Command::new("bash")
    .args(["-c", SCRIPT])
    .env("FORMS", include_str!("walks/forms.txt").trim())
    .env("ROWS", include_str!("walks/rows.txt").trim())
    .env("LOOK", include_str!("walks/look.txt").trim())
    .env("LOOKFORMS", include_str!("walks/lookforms.txt").trim())
    .output()
    .unwrap();
  println!("{}", String::from_utf8_lossy(&done.stdout));
  println!("{}", String::from_utf8_lossy(&done.stderr));
  panic!("so that it is shown");
}
