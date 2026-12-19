(** * Minigzip with abstract file actions

    The state, FILE type, pointer type and file actions are parameters.
    When [fopen] fails in [file_uncompress], the original driver leaves
    the gz handle open. The revision selected by [r2 = true] closes it.
    [mgg_fuzz_one_is_mg] identifies that revision with [mg_fuzz_one]
    for the concrete actions of [MgHarness]. *)

From Stdlib Require Import ZArith List Lia Bool String.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prelim Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.

Section MgG.
Context {St F ptr DS IS : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable gfuel : nat.
Variable r2 : bool.
(**    's sealed fopen ("w" / "wb" when the flag is true, else "rb"): the FILE, or [inr errno]. *)
Variable fopen_at : list Z -> bool -> M St (F + Z).
Variable fread : F -> Z -> M St (list Z * F).
Variable fwrite : F -> list Z -> M St (Z * F).
Variable fclose : F -> M St Z.
(** perror(msg) with errno e (strerror is inside). *)
Variable perror : list Z -> Z -> M St unit.
(**    's sealed unlink. *)
Variable unlink : list Z -> M St Z.
(** fprintf(stderr, ..) of musl's printf pieces. *)
Variable eprintf : list (list Z) -> M St unit.
Local Notation G := (gzst ptr DS IS).

Definition mgg_error (msg : option (list Z)) : M St unit :=
  eprintf (pieces_error (match msg with Some s => cstr s | None => NULL_STR end)).

Definition mgg_wr_handle_ok (f : option G) : bool :=
  match f with
  | Some g =>
      ((s_ain (g_strm g) =? 0) || match s_src (g_strm g) with SrcIn _ => true | _ => false end)
      && ((g_size g =? 0) || (s_ain (g_strm g) =? 0) || (in_off g + s_ain (g_strm g) <=? g_size g))
  | None => true
  end.

Fixpoint mgg_compress_loop (fuel : nat) (fin : F) (out : option G) : M St (F * option G) :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(bs, fin') <- fread fin MG_BUFLEN ;;
      if zlen bs =? 0 then mret (fin', out)
      else '(out', r) <- gzwrite gops gfuel out bs (zlen bs) ;;
           massert (mgg_wr_handle_ok out') ;;;
           (if r =? zlen bs then mret tt else mgg_error (fst (gzerror out'))) ;;;
           mgg_compress_loop fuel' fin' out'
  end.

Definition mgg_gz_compress (fuel : nat) (fin : F) (out : option G) : M St unit :=
  '(fin', out') <- mgg_compress_loop fuel fin out ;;
  _ <- fclose fin' ;;
  '(_, rc) <- gzclose gops gfuel out' ;;
  if rc =? Z_OK then mret tt else mgg_error (Some (str "failed gzclose")).

Fixpoint mgg_uncompress_loop (fuel : nat) (fin : option G) (out : F) : M St (option G * F) :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(fin', len, bs) <- gzread gops gfuel fin MG_BUFLENW ;;
      if len <? 0 then
        let '(msg, err) := gzerror fin' in
        massert (match err with Some e => (e =? Z_ERRNO) || (e =? Z_MEM_ERROR) | None => false end) ;;;
        mgg_error msg ;;; mret (fin', out)
      else if len =? 0 then mret (fin', out)
      else massert (zlen bs <=? MG_BUFLENW) ;;;
           '(w, out') <- fwrite out bs ;;
           if w =? len then mgg_uncompress_loop fuel' fin' out'
           else mgg_error (Some (str "failed fwrite")) ;;; mret (fin', out')
  end.

Definition mgg_gzu_end (fin : option G) : M St unit :=
  '(_, rc) <- gzclose gops gfuel fin ;;
  if rc =? Z_OK then mret tt else mgg_error (Some (str "failed gzclose")).

Definition mgg_gzu_tail (fin : option G) (out : F) : M St unit :=
  r <- fclose out ;;
  (if r =? 0 then mret tt else mgg_error (Some (str "failed fclose"))) ;;;
  mgg_gzu_end fin.

Definition mgg_gz_uncompress (fuel : nat) (fin : option G) (out : F) : M St unit :=
  '(fin', out') <- mgg_uncompress_loop fuel fin out ;; mgg_gzu_tail fin' out'.

Definition mgg_file_compress (fuel : nat) (mode : list Z) : M St Z :=
  o <- fopen_at IN_NAME false ;;
  match o with
  | inr e => perror IN_NAME e ;;; mret (-1)
  | inl fin =>
      out <- gzopen gops OUT_NAME mode ;;
      match out with
      | None => eprintf (pieces_cant_gzopen OUT_NAME) ;;; _ <- fclose fin ;; mret (-1)
      | Some _ => mgg_gz_compress fuel fin out ;;; _ <- unlink IN_NAME ;; mret 0
      end
  end.

(** file_uncompress; with [r2] the refused fopen closes the gz handle first (0003 r2). *)
Definition mgg_file_uncompress (fuel : nat) : M St Z :=
  fin <- gzopen gops OUT_NAME [114; 98] ;;
  match fin with
  | None => eprintf (pieces_cant_gzopen OUT_NAME) ;;; mret (-1)
  | Some _ =>
      o <- fopen_at IN_NAME true ;;
      match o with
      | inr e => perror OUT_NAME e ;;; (if r2 then _ <- gzclose gops gfuel fin ;; mret (-1) else mret (-1))
      | inl out => mgg_gz_uncompress fuel fin out ;;; _ <- unlink OUT_NAME ;; mret 0
      end
  end.

Fixpoint mgg_check_loop (fuel : nat) (d : list Z) (f : F) (off : Z) : M St F :=
  match fuel with
  | O => munr
  | S fuel' =>
      '(bs, f') <- fread f MG_BUFLEN ;;
      if zlen bs =? 0 then mret f'
      else massert ((off + zlen bs <=? zlen d)
                    && zl_eqb bs (firstn (List.length bs) (skipn (Z.to_nat off) d))) ;;;
           mgg_check_loop fuel' d f' (off + zlen bs)
  end.

(** One LLVMFuzzerTestOneInput(d). *)
Definition mgg_fuzz_one (d : list Z) : M St Z :=
  if (zlen d <? 1) || (MG_MAXSIZE <? zlen d) then mret 0 else
  let fuel := S (S (Z.to_nat (zlen d))) in
  o <- fopen_at IN_NAME true ;;
  match o with
  | inr e => perror IN_NAME e ;;; mret 0
  | inl f =>
      '(w, f') <- fwrite f d ;;
      (if w =? zlen d then mret tt else mgg_error (Some (str "failed fwrite"))) ;;;
      r <- fclose f' ;;
      (if r =? 0 then mret tt else mgg_error (Some (str "failed fclose"))) ;;;
      let mode := mg_outmode (hd 0 d) in
      rc <- mgg_file_compress fuel mode ;;
      (if rc =? 0 then
        (ru <- mgg_file_uncompress fuel ;;
         (if ru =? 0 then
            (o2 <- fopen_at IN_NAME false ;;
             match o2 with
             | inr e => perror IN_NAME e ;;; mret 0
             | inl g =>
                 g' <- mgg_check_loop fuel d g 0 ;;
                 r2' <- fclose g' ;;
                 (if r2' =? 0 then mret tt else mgg_error (Some (str "failed fclose"))) ;;;
                 mret 0
             end)
          else mret 0))
      else mret 0)
  end.

End MgG.

(** The copy is        's program: at MgHarness's own actions on [GSt] and the 0003 r2 harness ([r2 = true]). *)
Lemma mgg_fuzz_one_is_mg : forall {CE__ : Ceiling} {DS IS : Type} (gops : gz_ops (M GSt) gptr DS IS) (gfuel : nat)
    (strerror : Z -> list Z) (d : list Z),
  mgg_fuzz_one gops gfuel true mg_fopen_at mg_fread mg_fwrite mg_fclose (mg_perror strerror) mg_unlink
    stderr_fprintf d
  = mg_fuzz_one gops gfuel strerror d.
Proof. intros. reflexivity. Qed.
