(** * The patched gzio_fuzzer harness

    The patches in [patches/gzio_fuzzer] have the following effects.
    - patch 03 zero-fills the mode cell and the cells of cases 1, 2 and 11/3 before the copy, so each holds the
      copied input, then zeros, then the harness's NUL: [VZero] (GzioHarness's 11/4 already was), where the issued
      model has [VCopy] with stack junk;
    - patch 01 gives a zero-length VLA one byte (cases 3, 8, 19: [VNone (vsz1 sz)] / gzfread's [vsz_fread]);
    - patch 02 changes how cases 4 and 11/0-1 load their operands (memcpy for an unaligned cast), not the values,
      so the decoder ([GzioDecode]) is unchanged;
    - patch 05 returns 0 when mkstemp fails, before anything else ([fuzz_one_p]; the rest of the call is
      [fuzz_rest_p]).
    Every other line is GzioHarness's: [run_op_p] defers to [GzioHarness.run_op] for the cases the patches leave.
    The stack junk was the issued model's only pick that reaches a call's result (pc-inflate 01:11Z: case 1's tail
    moves x.pos, and a SEEK_SET after it can return -1 or not), so this is the model the ASan rows' exact traces
    can be stated over ((A1), team lead 01:32Z). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
Import ListNotations.
Local Open Scope Z_scope.

(** Patch 01: [sz ? sz : 1]. *)
Definition vsz1 (n : Z) : Z := if n =? 0 then 1 else n.

(** Patch 01 at case 19: [(sz && nitems) ? sz * nitems : 1]. *)
Definition vsz_fread (sz n : Z) : Z := if (sz =? 0) || (n =? 0) then 1 else sz * n.

Section HarnessP.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable hops : h_ops M.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).

Local Notation "x <- m ;; k" := (gbind ops m (fun x => k)) (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (gbind ops m (fun _ => k)) (at level 61, right associativity).

(** One operation, patched: the cells of cases 1, 2 and 11/3 zero-filled, those of 3, 8 and 19 never empty. *)
Definition run_op_p (file : option G) (o : gop) : M (option G * bool)%type :=
  let cell := fun (i : vla_init) => h_vla_open hops i in
  let close := h_vla_close hops in
  match o with
  | GPuts v => s <- cell (VZero v) ;; '(f, r) <- gzputs ops gfuel file (upto_nul s) ;; close ;;; ret (f, r <? 0)
  | GFwrite sz n v =>
      s <- cell (VZero v) ;; '(f, r) <- gzfwrite ops gfuel s sz n file ;; close ;;; ret (f, r =? 0)
  | GRead sz =>
      _ <- cell (VNone (vsz1 sz)) ;; '(f, r, _) <- gzread ops gfuel file sz ;; close ;;; ret (f, r <? 0)
  | GGets sz => _ <- cell (VNone (vsz1 sz)) ;; '(f, _) <- gzgets ops gfuel file sz ;; close ;;; ret (f, false)
  | GPrintfS v =>
      s <- cell (VZero v) ;; '(f, _) <- gzprintf ops gfuel file FMT_S [GaStr (upto_nul s)] ;; close ;;; ret (f, false)
  | GFread sz n =>
      _ <- cell (VNone (vsz_fread sz n)) ;; '(f, _, _) <- gzfread ops gfuel sz n file ;; close ;;; ret (f, false)
  | _ => run_op ops hops gfuel file o
  end.

(** At most two operations, the second only if the first did not end the call. *)
Fixpoint run_ops_p (file : option G) (os : list gop) : M (option G * bool)%type :=
  match os with
  | [] => ret (file, false)
  | o :: os' =>
      '(file', stop) <- run_op_p file o ;;
      if stop then ret (file', true) else run_ops_p file' os'
  end.

(** The rest of one patched call, once mkstemp has created the temporary file and the harness has closed it: the
    mode cell zero-filled (patch 03), gzopen, the operations, gzclose, remove. *)
Definition fuzz_rest_p (d : list Z) : M Z :=
  let pl := dec_plan d in
  m <- h_vla_open hops (VZero (p_mode pl)) ;;
  file <- gzopen ops GZIO_NAME (upto_nul m) ;;
  '(file', stop) <- run_ops_p file (p_ops pl) ;;
  _ <- gzclose ops gfuel file' ;;
  _ <- remove_path ops hops GZIO_NAME ;;
  h_vla_close hops ;;;
  ret (if stop then -1 else 0).

(** If [mkstemp] fails, the driver returns 0 without touching a file.
    Otherwise it closes the new file and continues with [fuzz_rest_p]. *)
Definition fuzz_one_p (d : list Z) : M Z :=
  rfd <- c_open ops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE ;;
  match rfd with
  | inl fd => _ <- c_close ops fd ;; fuzz_rest_p d
  | inr _ => ret 0
  end.

(** The adapter's calls over the patched harness (the adapter itself is unpatched). *)
Fixpoint run_calls_p (d : list Z) (n : nat) (bad : bool) : M bool :=
  match n with
  | O => ret bad
  | S n' =>
      rc' <- fuzz_one_p d ;; h_stdout hops (dec_line rc') ;;;
      run_calls_p d n' (bad || negb ((rc' =? 0) || (rc' =? -1)))
  end.

Definition target_run_p (d : list Z) (cfg : list Z) : M Z :=
  let c := match cfg with [] => 0 | b :: _ => b end in
  let calls := Z.to_nat (Z.land c 3 + 1) in
  a <- (if zlen d =? 0 then ret (Some None)
        else p <- gmalloc ops (zlen d) ;; ret (match p with None => None | Some q => Some (Some q) end)) ;;
  match a with
  | None => ret 2
  | Some owned =>
      bad <- run_calls_p d calls false ;;
      gfree ops owned ;;;
      ret (if bad then 78 else 0)
  end.

End HarnessP.
