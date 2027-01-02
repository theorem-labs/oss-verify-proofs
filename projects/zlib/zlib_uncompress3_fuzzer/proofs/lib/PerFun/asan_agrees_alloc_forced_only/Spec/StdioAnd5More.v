(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 12 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Monad.v, SHA-256
   ed080f1ef149af2bf8b07a818955001d58530ce8589b0a6aefa0adf77af5e58f and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Stdio.v, SHA-256
   2b4f4cb9be91b13531dd8edeeb7ec7645691cc83970c5c1432648ff20da14ceb and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Driver.v, SHA-256
   9a0ea5ed533813b7e08a82dddeb69fdb169b3e794a3e16256e9865d965b3ef65 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MSafe.v, SHA-256
   77db5620e70750c232c48d457ba3ff5cabef1eefe11c6fe1ffdfbc80c4a6c1a8 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Sim.v, SHA-256
   58c1ef1dfc60ec32a20572aa8bfc705eb2b9395803929a5c2389393082d6458e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MPaths.v, SHA-256
   8dc528ca4d6b6b546fa52756996bacc9f967c894c2d3d2f3e836469d343b4321; 6 files joined in one, each a module with its old
   name; only the target's name and the library's path; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/SimAnd5More.v, SHA-256
   c4f8d06f8e8f03c6a2d734266aa79536b2c190840f7fb93e47ed30778088de8b; 6 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/StdioAnd5More.v, SHA-256
   2bab37096c8847197bdac0edacc8dc177703fb01c3952446155f109910031c2e; with the module paths of this target. *)
(* 6 modules, each named after the file that it was; other files name them StdioAnd5More.<module>: Monad, Stdio,
   Driver, MSafe, Sim, MPaths. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.

Module Monad.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section Monad.
Context {St : Type}.

Definition M (A : Type) : Type := St -> itree node (exc (A * St)).

Definition mret {A} (a : A) : M A := fun s => Ret (Ok (a, s)).
Definition mbind {A B} (m : M A) (f : A -> M B) : M B :=
  fun s => ebind (m s) (fun p => f (fst p) (snd p)).
Definition munr {A} : M A := fun _ => Ret Unr.
Definition mget : M St := fun s => Ret (Ok (s, s)).
Definition mupd (f : St -> St) : M unit := fun s => Ret (Ok (tt, f s)).
Definition msys {A} (n : node) (dec : resp -> option A) : M A :=
  fun s => enode n (fun r => match dec r with Some a => Some (a, s) | None => None end).
Definition mwhen (b : bool) (m : M unit) : M unit := if b then m else mret tt.

Fixpoint mloop {X R} (fuel : nat) (body : X -> M (X + R)) (x : X) : M R :=
  match fuel with
  | O => munr
  | S fuel' => mbind (body x) (fun s => match s with
                                        | inl x' => mloop fuel' body x'
                                        | inr r => mret r
                                        end)
  end.

Lemma mbind_mret : forall {A B} (a : A) (f : A -> M B) s, mbind (mret a) f s = f a s.
Proof using St. ltac2:(PinC.pin_clear [@St]). reflexivity. Qed.

Section Machine.
Variable segs : list Segment.

Definition implM {A} (c : M A) (s : St) (Q : A -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
  impl segs (at_node segs) (c s) (epost (fun p => Q (fst p) (snd p))) ms.

Lemma implM_ret : forall {A} (a : A) s Q ms, evt segs (Q a s) ms -> implM (mret a) s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]). intros A a s Q ms H. unfold implM, mret. apply impl_ret_ok.
  exact H. Qed.

Lemma implM_unr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM munr s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]). intros. unfold implM, munr. apply impl_ret_unr. Qed.

Lemma implM_bind : forall {A B} (m : M A) (f : A -> M B) s Q1 Q ms,
  implM m s Q1 ms ->
  (forall a s' ms', Q1 a s' ms' -> implM (f a) s' Q ms') ->
  implM (mbind m f) s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]).
  intros A B m f s Q1 Q ms Hm Hf. unfold implM, mbind in *.
  eapply impl_ebind; [exact Hm|]. intros [a s'] ms' H. cbn in *. apply Hf. exact H.
Qed.

Lemma implM_mono : forall {A} (m : M A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
  implM m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implM m s Q' ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]).
  intros A m s Q Q' ms H HQ. unfold implM in *. eapply impl_epost_mono; [exact H|].
  intros [a s'] ms'; cbn; auto.
Qed.

Lemma implM_sys : forall {A} n (dec : resp -> option A) s Q ms,
  evt segs (fun ms1 => at_node segs n ms1 /\
                       forall rsp a, dec rsp = Some a -> evt segs (Q a s) (nret ms1 rsp)) ms ->
  implM (msys n dec) s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]).
  intros A n dec s Q ms H. unfold implM, msys. apply impl_enode.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp [a s'] E. cbn. specialize (Hk rsp).
  destruct (dec rsp) as [a'|]; [|discriminate]. inversion E; subst. apply Hk. reflexivity.
Qed.

Lemma implM_get : forall s Q ms, evt segs (Q s s) ms -> implM mget s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]). intros. unfold implM, mget. apply impl_ret_ok. exact H. Qed.
Lemma implM_upd : forall f s Q ms, evt segs (Q tt (f s)) ms -> implM (mupd f) s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]). intros. unfold implM, mupd. apply impl_ret_ok. exact H. Qed.

Lemma implM_evt : forall {A} (c : M A) s Q P ms,
  evt segs P ms -> (forall ms', P ms' -> implM c s Q ms') -> implM c s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]). intros A c s Q P ms H K. unfold implM in *. eapply impl_evt;
  eauto. Qed.

Lemma implM_loop_S : forall {X R} fuel (body : X -> M (X + R)) x s Q ms,
  implM (body x) s (fun r s' ms' => match r with
                                   | inl x' => implM (mloop fuel body x') s' Q ms'
                                   | inr v => evt segs (Q v s') ms'
                                   end) ms ->
  implM (mloop (S fuel) body x) s Q ms.
Proof using St segs. ltac2:(PinC.pin_clear [@St; @segs]).
  intros X R fuel body x s Q ms H. cbn [mloop]. eapply implM_bind; [exact H|].
  intros [x'|v] s' ms' H'; cbn in H'.
  - exact H'.
  - apply implM_ret. exact H'.
Qed.

End Machine.
End Monad.

Arguments M St A : clear implicits.

Declare Scope mspec_scope.
Notation "x <- m ;; k" := (mbind m (fun x => k)) (at level 100, m at next level, right associativity) : mspec_scope.
Notation "m ;;; k" := (mbind m (fun _ => k)) (at level 100, right associativity) : mspec_scope.
Notation "' p <- m ;; k" := (mbind m (fun x => let 'p := x in k)) (at level 100, p pattern, m at next level, right associativity) : mspec_scope.
End Monad.

Module Stdio.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String
  Stdlib.Strings.Ascii.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition to_bytes (l : list Z) : list byte := map (Z_to_bv 8) l.
Definition TIOCGWINSZ : Z := 21523.
Definition STDOUT_BUFSIZ : Z := 1024.
Definition INTERNAL_BUFSIZ : Z := 80.

Record stdout_st := mkStdout {
  so_active : bool;
  so_buf : list Z;
  so_lbf_nl : bool;
  so_first : bool
}.
Definition stdout_init : stdout_st := mkStdout false [] true true.

Section StdioWrite.
Context {St : Type}.
Let M := @M St.

Definition iov_total (iov : list (list Z)) : Z := zlength (concat iov).

Definition iov_advance (iov : list (list Z)) (cnt : Z) : list (list Z) :=
  match iov with
  | [] => []
  | [a] => [skipn (Z.to_nat cnt) a]
  | a :: b :: _ =>
      if zlength a <? cnt then [skipn (Z.to_nat (cnt - zlength a)) b]
      else [skipn (Z.to_nat cnt) a; b]
  end.

Fixpoint stdio_write_loop (fuel : nat) (fd : Z) (iov : list (list Z)) : M unit :=
  match fuel with
  | O => munr
  | S fuel' =>
      cnt <- msys (NWritev fd (map to_bytes iov)) (dec_writev (iov_total iov)) ;;
      if cnt =? iov_total iov then mret tt
      else stdio_write_loop fuel' fd (iov_advance iov cnt)
  end.

Definition WRITE_MAX : Z := 67108864.
Definition stdio_write (fd : Z) (buf s : list Z) : M unit :=
  if WRITE_MAX <? zlength buf + zlength s then munr
  else stdio_write_loop (S (Z.to_nat (zlength buf + zlength s))) fd
                        (match buf with [] => [s] | _ => [buf; s] end).
End StdioWrite.

Section Stdio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Let M := @M St.
Definition upd_so (f : stdout_st -> stdout_st) : M unit := mupd (fun s => set_so (f (get_so s)) s).
Definition rd_so : M stdout_st := mbind mget (fun s => mret (get_so s)).

Definition stdout_stdio_write (s : list Z) : M unit :=
  so <- rd_so ;;
  stdio_write 1 (so_buf so) s ;;;
  upd_so (fun so => mkStdout true [] (so_lbf_nl so) (so_first so)).

Definition stdout_writefn (s : list Z) : M unit :=
  so <- rd_so ;;
  (if so_first so then
     upd_so (fun so => mkStdout (so_active so) (so_buf so) (so_lbf_nl so) false) ;;;
     r <- msys (NIoctl 1 TIOCGWINSZ) dec_ioctl ;;
     match r with
     | SErr _ => upd_so (fun so => mkStdout (so_active so) (so_buf so) false (so_first so))
     | SVal _ => munr
     end
   else mret tt) ;;;
  stdout_stdio_write s.

Definition after_last_nl (s : list Z) : Z :=
  fold_left (fun acc ib => if snd ib =? 10 then fst ib + 1 else acc)
            (combine (map Z.of_nat (seq 0 (length s))) s) 0.

Definition stdout_towrite : M unit :=
  upd_so (fun so => if so_active so then so else mkStdout true [] (so_lbf_nl so) (so_first so)).

Definition stdout_fwritex (s : list Z) : M unit :=
  stdout_towrite ;;;
  so <- rd_so ;;
  if STDOUT_BUFSIZ - zlength (so_buf so) <? zlength s
  then stdout_writefn s
  else if so_lbf_nl so then
    let i := after_last_nl s in
    (if 0 <? i then stdout_writefn (firstn (Z.to_nat i) s) else mret tt) ;;;
    upd_so (fun so => mkStdout (so_active so) (so_buf so ++ skipn (Z.to_nat i) s) (so_lbf_nl so) (so_first so))
  else
    upd_so (fun so => mkStdout (so_active so) (so_buf so ++ s) (so_lbf_nl so) (so_first so)).

Fixpoint out_pieces (ps : list (list Z)) : M unit :=
  match ps with
  | [] => mret tt
  | p :: ps' => stdout_fwritex p ;;; out_pieces ps'
  end.
Definition stdout_vprintf (pieces : list (list Z)) : M unit :=
  stdout_towrite ;;; out_pieces pieces.

Definition stdout_exit_flush : M unit :=
  so <- rd_so ;;
  if (0 <? zlength (so_buf so)) then stdout_writefn [] else mret tt.

Fixpoint stderr_pieces (buf : list Z) (ps : list (list Z)) : M (list Z) :=
  match ps with
  | [] => mret buf
  | p :: ps' =>
      if INTERNAL_BUFSIZ - zlength buf <? zlength p
      then (stdio_write 2 buf p ;;; stderr_pieces [] ps')
      else stderr_pieces (buf ++ p) ps'
  end.
Definition stderr_fprintf (pieces : list (list Z)) : M unit :=
  buf <- stderr_pieces [] pieces ;;
  stdio_write 2 buf [].

Definition stderr_fwrite (s : list Z) : M unit :=
  if 0 <? zlength s then stdio_write 2 [] s else mret tt.

End Stdio.

Definition str (s : string) : list Z :=
  map (fun a => Z.of_N (N_of_ascii a)) (list_ascii_of_string s).

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint digits_aux (fuel : nat) (n : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => acc
  | S f => if n =? 0 then acc else digits_aux f (n / 10) (48 + n mod 10 :: acc)
  end.
Definition fmt_u (n : Z) : list Z := digits_aux 20 n [].

Definition pieces_pct_d (v : Z) : list (list Z) :=
  if v =? 0 then [ []; []; [48]; []; [10] ]
  else if v <? 0 then [ []; [45]; fmt_u (- v); [10] ]
  else [ []; []; fmt_u v; [10] ].
Definition pieces_usage (argv0 : list Z) : list (list Z) :=
  [ str "usage: "; []; []; argv0; str " INPUT" ++ [10] ].
Definition pieces_cannot_open (path : list Z) : list (list Z) :=
  [ str "cli: cannot open "; []; []; path; [10] ].
Definition pieces_read_error (path : list Z) : list (list Z) :=
  [ str "cli: read error on "; []; []; path; [10] ].
Definition pieces_oom : list (list Z) := [ str "cli: out of memory" ++ [10] ].
Definition pieces_too_big : list (list Z) :=
  [ str "cli: input >= "; []; []; str "67108864"; str " bytes, refused" ++ [10] ].
Definition pieces_short_hdr : list (list Z) := [ str "cli: input shorter than header" ++ [10] ].
Definition pieces_cfg_overrun : list (list Z) := [ str "cli: config_len overruns input" ++ [10] ].

Example pieces_usage_concat :
  concat (pieces_usage (str "prog")) = str "usage: prog INPUT" ++ [10].
Proof. vm_compute. reflexivity. Qed.
Example pieces_pct_d_0 : concat (pieces_pct_d 0) = str "0" ++ [10].
Proof. vm_compute. reflexivity. Qed.
Example pieces_pct_d_m120 : concat (pieces_pct_d (-120)) = str "-120" ++ [10].
Proof. vm_compute. reflexivity. Qed.
Example after_last_nl_ex1 : after_last_nl (str "ab" ++ [10] ++ str "cd") = 3.
Proof. vm_compute. reflexivity. Qed.
Example after_last_nl_ex2 : after_last_nl (str "abc") = 0.
Proof. vm_compute. reflexivity. Qed.
Example iov_advance_ex1 : iov_advance [[1;2;3];[4;5]] 3 = [[];[4;5]].
Proof. vm_compute. reflexivity. Qed.
Example iov_advance_ex2 : iov_advance [[1;2;3];[4;5]] 4 = [[5]].
Proof. vm_compute. reflexivity. Qed.
Example iov_advance_ex3 : iov_advance [[];[4;5]] 1 = [[5]].
Proof. vm_compute. reflexivity. Qed.
End Stdio.

Module Driver.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad Stdio.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Definition MAX_INPUT : Z := 67108864.
Definition HDR_MIN : Z := 6.
Definition COUNT_MAX : Z := 251.

Inductive diag_msg : Type :=
| DUsage (argv0 : list Z)
| DCannotOpen (path : list Z)
| DReadError (path : list Z)
| DOom
| DTooBig
| DShortHdr
| DCfgOverrun.

Record IOStyle (St : Type) := mkIO {
  io_diag : diag_msg -> M St unit;
  io_emit : Z -> M St unit;
  io_exit : M St unit
}.
Arguments io_diag {St} _.
Arguments io_emit {St} _.
Arguments io_exit {St} _.

Section Driver.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Variable read_stage : Z.
Variable alloc_init : Z -> M St unit.
Variable run : Z -> list Z -> M St Z.
Variable alloc_count : M St Z.

Inductive rd_result : Type :=
| RdExit
| RdDone (buf : ptr) (content : list Z).

Record rd_st := mkRd { rd_buf : ptr; rd_cap : Z; rd_content : list Z }.

Definition u8s_of_bytes (bs : list byte) : list Z := map bv_unsigned bs.

Definition read_loop_body (fd : Z) (path : list Z) (st : rd_st) : M St (rd_st + rd_result) :=
  let len := zlength (rd_content st) in
  g <- (if len =? rd_cap st then
          if MAX_INPUT <=? rd_cap st then
            io_diag io DTooBig ;;; mret None
          else
            nb <- drv_malloc (rd_cap st * 2) ;;
            match nb with
            | None => io_diag io DOom ;;; mret None
            | Some nb' => drv_free (rd_buf st) ;;;
                          mret (Some (mkRd nb' (rd_cap st * 2) (rd_content st)))
            end
        else mret (Some st)) ;;
  match g with
  | None => mret (inr RdExit)
  | Some st1 =>
      let want0 := rd_cap st1 - len in
      let want := if 65536 <? want0 then 65536 else want0 in
      a <- msys (NRead fd read_stage want) (dec_read read_stage want) ;;
      match a with
      | RdErr _ => io_diag io (DReadError path) ;;; mret (inr RdExit)
      | RdData bs =>
          if (length bs =? 0)%nat then mret (inr (RdDone (rd_buf st1) (rd_content st1)))
          else mret (inl (mkRd (rd_buf st1) (rd_cap st1) (rd_content st1 ++ u8s_of_bytes bs)))
      end
  end.

Definition READ_FUEL : nat := Z.to_nat (MAX_INPUT + 16).

Definition read_all (path : list Z) : M St rd_result :=
  r <- msys (NOpen (map (Z_to_bv 8) path)) dec_open ;;
  match r with
  | SErr _ => io_diag io (DCannotOpen path) ;;; mret RdExit
  | SVal fd =>
      b <- drv_malloc 65536 ;;
      match b with
      | None => io_diag io DOom ;;; mret RdExit
      | Some buf =>
          res <- mloop READ_FUEL (read_loop_body fd path) (mkRd buf 65536 []) ;;
          match res with
          | RdExit => mret RdExit
          | RdDone buf' content => _ <- msys (NClose fd) dec_close ;; mret (RdDone buf' content)
          end
      end
  end.

Definition le16 (l : list Z) : Z := znth l 0 + znth l 1 * 256.
Definition le32 (l : list Z) : Z := znth l 0 + znth l 1 * 2^8 + znth l 2 * 2^16 + znth l 3 * 2^24.

Definition exit_model (code : Z) : M St Empty_set :=
  io_exit io ;;;
  msys (NExit code) dec_exit.

End Driver.

Section IO_S.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Definition s_diag (d : diag_msg) : M St unit :=
  match d with
  | DUsage argv0 => stderr_fprintf (pieces_usage argv0)
  | DCannotOpen p => stderr_fprintf (pieces_cannot_open p)
  | DReadError p => stderr_fprintf (pieces_read_error p)
  | DOom => stderr_fwrite (concat pieces_oom)
  | DTooBig => stderr_fprintf pieces_too_big
  | DShortHdr => stderr_fwrite (concat pieces_short_hdr)
  | DCfgOverrun => stderr_fwrite (concat pieces_cfg_overrun)
  end.
Definition s_emit (v : Z) : M St unit := stdout_vprintf get_so set_so (pieces_pct_d v).
Definition io_S : IOStyle St := mkIO St s_diag s_emit (stdout_exit_flush get_so set_so).
End IO_S.
End Driver.

Module MSafe.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.


Fixpoint twf {R} (t : itree node R) (mo : Model) (P : R -> Model -> Prop) : Prop :=
  match t with
  | Ret r => P r mo
  | Vis n k => nsafe n mo /\ forall rsp mo' evs, nstep n mo rsp mo' evs -> twf (k rsp) mo' P
  end.

Lemma twf_mono : forall {R} (t : itree node R) mo (P P' : R -> Model -> Prop),
  twf t mo P -> (forall r mo1, P r mo1 -> P' r mo1) -> twf t mo P'.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P P' H HP; cbn in *.
  - apply HP. exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH; eauto.
Qed.

Lemma twf_bind : forall {A B} (t : itree node A) (f : A -> itree node B) mo (P : B -> Model -> Prop),
  twf t mo (fun a mo1 => twf (f a) mo1 P) -> twf (ITree.bind node t f) mo P.
Proof.
  intros A B t. induction t as [r|n k IH]; intros f mo P H; cbn in *.
  - exact H.
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. eapply Hk; eauto.
Qed.

Lemma twf_tsafe : forall {R} (t : itree node R) mo P, twf t mo P -> tsafe nstep nsafe t mo.
Proof.
  intros R t. induction t as [r|n k IH]; intros mo P H; cbn in *; [exact I|].
  destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. eapply IH. eapply Hk; eauto.
Qed.

Lemma twf_tpath : forall {R} (t : itree node R) mo P tr r mo',
  twf t mo P -> tpath nstep t mo tr r mo' -> P r mo'.
Proof.
  intros R t. induction t as [r0|n k IH]; intros mo P tr r mo' H Hp; cbn in *.
  - destruct Hp as (<- & -> & ->). exact H.
  - destruct H as [_ Hk]. destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & _).
    eapply IH; [eapply Hk; exact Hst| exact Hp].
Qed.

Definition etwf {A} (t : itree node (exc A)) (mo : Model) (Q : A -> Model -> Prop) : Prop :=
  twf t mo (fun r mo1 => match r with Unr => False | Ok a => Q a mo1 end).

Lemma etwf_mono : forall {A} (t : itree node (exc A)) mo (Q Q' : A -> Model -> Prop),
  etwf t mo Q -> (forall a mo1, Q a mo1 -> Q' a mo1) -> etwf t mo Q'.
Proof.
  intros A t mo Q Q' H HQ. unfold etwf in *. eapply twf_mono; [exact H|].
  intros [|a] mo1; cbn; auto.
Qed.

Lemma etwf_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) mo Q,
  etwf t mo (fun a mo1 => etwf (f a) mo1 Q) -> etwf (ebind t f) mo Q.
Proof.
  intros A B t f mo Q H. unfold etwf, ebind in *. apply twf_bind.
  eapply twf_mono; [exact H|]. intros [|a] mo1 Ha; cbn; [destruct Ha| exact Ha].
Qed.

Lemma etwf_leaves : forall {A} (t : itree node (exc A)) mo,
  etwf t mo (fun _ _ => False) -> leaves_unreachable_m nstep t mo /\ tsafe nstep nsafe t mo.
Proof.
  intros A t mo H. split.
  - intros tr r mo' Hp. pose proof (twf_tpath t mo _ tr r mo' H Hp) as HP. destruct r; exact HP.
  - eapply twf_tsafe. exact H.
Qed.


Section MSpec.
Context {St : Type}.

Definition assn : Type := St -> Model -> Prop.

Definition mspec {A} (P : assn) (m : M St A) (Q : A -> assn) : Prop :=
  forall s mo, P s mo -> etwf (m s) mo (fun p mo' => Q (fst p) (snd p) mo').

Lemma mspec_ret {A} (a : A) (P : assn) (Q : A -> assn) :
  (forall s mo, P s mo -> Q a s mo) -> mspec P (mret a) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_bind {A B} (m : M St A) (f : A -> M St B) (P : assn) (Q1 : A -> assn) (Q : B -> assn) :
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (mbind m f) Q.
Proof.
  intros Hm Hf s mo HP. unfold mbind. apply etwf_ebind.
  eapply etwf_mono; [exact (Hm s mo HP)|]. intros [a s1] mo1 H1. cbn in *. exact (Hf a s1 mo1 H1).
Qed.

Lemma mspec_conseq {A} (m : M St A) (P P' : assn) (Q Q' : A -> assn) :
  mspec P m Q -> (forall s mo, P' s mo -> P s mo) -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec P' m Q'.
Proof.
  intros Hm HP HQ s mo HP'. eapply etwf_mono; [exact (Hm s mo (HP _ _ HP'))|].
  intros [a s1] mo1; cbn; auto.
Qed.

Lemma mspec_pre {A} (m : M St A) (P P' : assn) (Q : A -> assn) :
  mspec P m Q -> (forall s mo, P' s mo -> P s mo) -> mspec P' m Q.
Proof. intros Hm HP. eapply mspec_conseq; eauto. Qed.

Lemma mspec_post {A} (m : M St A) (P : assn) (Q Q' : A -> assn) :
  mspec P m Q -> (forall a s mo, Q a s mo -> Q' a s mo) -> mspec P m Q'.
Proof. intros Hm HQ. eapply mspec_conseq; eauto. Qed.

Lemma mspec_get (P : assn) : mspec P mget (fun s' s mo => s' = s /\ P s mo).
Proof. intros s mo HP. cbn. auto. Qed.

Lemma mspec_upd (P : assn) (f : St -> St) : mspec P (mupd f) (fun _ s mo => exists s0, s = f s0 /\ P s0 mo).
Proof. intros s mo HP. cbn. eauto. Qed.

Lemma mspec_upd' (P : assn) (Q : unit -> assn) (f : St -> St) :
  (forall s mo, P s mo -> Q tt (f s) mo) -> mspec P (mupd f) Q.
Proof. intros H s mo HP. cbn. apply H. exact HP. Qed.

Lemma mspec_sys {A} (n : node) (dec : resp -> option A) (P : assn) (Q : A -> assn) :
  (forall s mo, P s mo ->
     nsafe n mo /\
     forall rsp mo' evs, nstep n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo') ->
  mspec P (msys n dec) Q.
Proof.
  intros H s mo HP. destruct (H s mo HP) as [Hs Hk]. unfold msys. cbn. split; [exact Hs|].
  intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as (a & -> & HQ). exact HQ.
Qed.

Lemma mspec_if {A} (b : bool) (m1 m2 : M St A) (P : assn) Q :
  (b = true -> mspec P m1 Q) -> (b = false -> mspec P m2 Q) -> mspec P (if b then m1 else m2) Q.
Proof. intros H1 H2. destruct b; auto. Qed.

Lemma mspec_if_pre {A} (b : bool) (m1 m2 : M St A) (P : assn) Q :
  mspec (fun s mo => P s mo /\ b = true) m1 Q -> mspec (fun s mo => P s mo /\ b = false) m2 Q ->
  mspec P (if b then m1 else m2) Q.
Proof. intros H1 H2 s mo HP. destruct b; [apply H1|apply H2]; auto. Qed.

Lemma mspec_pure {A} (P : assn) (phi : Prop) (m : M St A) (Q : A -> assn) :
  (phi -> mspec P m Q) -> mspec (fun s mo => P s mo /\ phi) m Q.
Proof. intros H s mo [HP Hphi]. exact (H Hphi s mo HP). Qed.

Lemma mspec_pointwise {A} (P : assn) (m : M St A) (Q : A -> assn) :
  (forall s mo, P s mo -> mspec (fun s' mo' => s' = s /\ mo' = mo) m Q) -> mspec P m Q.
Proof. intros H s mo HP. apply (H s mo HP). auto. Qed.

Lemma mspec_loop {X R} (body : X -> M St (X + R)) (I : X -> assn) (Q : R -> assn) (meas : X -> nat) :
  (forall x, mspec (I x) (body x)
     (fun r s mo => match r with
                    | inl x' => I x' s mo /\ (meas x' < meas x)%nat
                    | inr v => Q v s mo
                    end)) ->
  forall fuel x, (meas x < fuel)%nat -> mspec (I x) (mloop fuel body x) Q.
Proof.
  intros Hb fuel. induction fuel as [|fuel IH]; intros x Hf; [lia|].
  cbn [mloop]. eapply mspec_bind; [apply Hb|].
  intros [x'|v]; cbn.
  - intros s mo [HI Hm]. apply (IH x'); [lia| exact HI].
  - apply mspec_ret. auto.
Qed.

Lemma mspec_seq {A B} (m : M St A) (f : A -> M St B) (P R : assn) (Q : B -> assn) :
  mspec P m (fun _ => R) -> (forall a, mspec R (f a) Q) -> mspec P (mbind m f) Q.
Proof. intros Hm Hf. eapply mspec_bind; [exact Hm|]. intros a. apply Hf. Qed.

End MSpec.

Arguments assn St : clear implicits.
Arguments mspec {St A} P m Q.
End MSafe.

Module Sim.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad MSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope mspec_scope.

Section Sim.
Context {StG StC : Type}.
Variable debtG : StG -> list event.
Variable debtC : StC -> list event.
Variable stepG : node -> Model -> resp -> Model -> list event -> Prop.

Definition rel : Type := StG -> Model -> StC -> Model -> Prop.

Definition fsim {A B} (R : rel) (mG : M StG A) (mC : M StC B) (Q : A -> B -> rel) : Prop :=
  forall sG moG sC moC, R sG moG sC moC ->
    (forall trG a sG' moG', tpath stepG (mG sG) moG trG (Ok (a, sG')) moG' ->
       exists trC b sC' moC' v,
         tpath nstep (mC sC) moC trC (Ok (b, sC')) moC'
         /\ trG ++ debtG sG' = debtG sG ++ v /\ trC ++ debtC sC' = debtC sC ++ v
         /\ Q a b sG' moG' sC' moC')
    /\ (forall trG, texit stepG nexit (mG sG) moG trG ->
       exists trC v, texit nstep nexit (mC sC) moC trC /\ trG = debtG sG ++ v /\ trC = debtC sC ++ v).

End Sim.

Arguments rel StG StC : clear implicits.
End Sim.

Module MPaths.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad Sim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope mspec_scope.

Section Paths.
Context {st : node -> Model -> resp -> Model -> list event -> Prop}.

Lemma tpath_msys_ok {St A} : forall n (dec : resp -> option A) (s s' : St) mo tr a mo',
  tpath st (msys n dec s) mo tr (Ok (a, s')) mo' <-> exists rsp, st n mo rsp mo' tr /\ dec rsp = Some a /\ s' = s.
Proof.
  intros n dec s s' mo tr a mo'. unfold msys. rewrite tpath_enode. split.
  - intros (rsp & Hst & E). exists rsp. destruct (dec rsp) as [a'|]; [|discriminate]. injection E as <- <-. auto.
  - intros (rsp & Hst & Hd & ->). exists rsp. rewrite Hd. auto.
Qed.

Lemma tpath_msys_any {St A} : forall n (dec : resp -> option A) (s : St) mo tr x mo',
  tpath st (msys n dec s) mo tr x mo' -> exists rsp, st n mo rsp mo' tr /\
    x = match dec rsp with Some a => Ok (a, s) | None => Unr end.
Proof.
  intros n dec s mo tr x mo' Hp. unfold msys in Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hst & E).
  exists rsp. split; [exact Hst|]. destruct (dec rsp); subst; reflexivity.
Qed.

Lemma tpath_mbind_ok {St A B} : forall (m : StdioAnd5More.Monad.M St A) (k : A -> StdioAnd5More.Monad.M St B) s mo tr x
  mo',
  tpath st (mbind m k s) mo tr (Ok x) mo' <->
  exists tr1 a s1 mo1 tr2, tpath st (m s) mo tr1 (Ok (a, s1)) mo1 /\ tpath st (k a s1) mo1 tr2 (Ok x) mo' /\ tr = tr1 ++ tr2.
Proof.
  intros m k s mo tr x mo'. unfold mbind. rewrite tpath_ebind. split.
  - intros [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & ->)]; [discriminate|]. exists tr1, a, s1, mo1, tr2. auto.
  - intros (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & ->). right. exists tr1, (a, s1), mo1, tr2. auto.
Qed.

Lemma tpath_mbind_any {St A B} : forall (m : StdioAnd5More.Monad.M St A) (k : A -> StdioAnd5More.Monad.M St B) s mo tr x
  mo',
  tpath st (mbind m k s) mo tr x mo' ->
  (tpath st (m s) mo tr Unr mo' /\ x = Unr)
  \/ exists tr1 a s1 mo1 tr2, tpath st (m s) mo tr1 (Ok (a, s1)) mo1 /\ tpath st (k a s1) mo1 tr2 x mo' /\ tr = tr1 ++ tr2.
Proof.
  intros m k s mo tr x mo' Hp. unfold mbind in Hp. apply tpath_ebind in Hp.
  destruct Hp as [[Hp E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & ->)]; [left; auto|]. right. exists tr1, a, s1, mo1, tr2. auto.
Qed.

Lemma tpath_mret {St A} : forall (a : A) (s : St) mo tr x mo',
  tpath st (mret a s) mo tr x mo' <-> x = Ok (a, s) /\ mo' = mo /\ tr = [].
Proof. intros. cbn. split; intros (E & -> & ->); auto. Qed.

Lemma tpath_mupd {St} : forall (f : St -> St) s mo tr x mo',
  tpath st (mupd f s) mo tr x mo' <-> x = Ok (tt, f s) /\ mo' = mo /\ tr = [].
Proof. intros. cbn. split; intros (E & -> & ->); auto. Qed.

Lemma texit_msys_nonexit {St A} : forall n (dec : resp -> option A) (s : St) mo tr,
  match n with NExit _ => False | _ => True end -> ~ texit st nexit (msys n dec s) mo tr.
Proof.
  intros n dec s mo tr Hn Hx. unfold msys in Hx. apply texit_enode in Hx. destruct Hx as (code & mo' & Hex & _).
  destruct n; cbn in Hex; try exact Hex. exact Hn.
Qed.

Lemma texit_mbind {St A B} : forall (m : StdioAnd5More.Monad.M St A) (k : A -> StdioAnd5More.Monad.M St B) s mo tr,
  texit st nexit (mbind m k s) mo tr ->
  texit st nexit (m s) mo tr \/ exists tr1 a s1 mo1 tr2, tpath st (m s) mo tr1 (Ok (a, s1)) mo1 /\ texit st nexit (k a s1) mo1 tr2 /\ tr = tr1 ++ tr2.
Proof.
  intros m k s mo tr Hx. unfold mbind in Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & ->)]; [left; exact Hx|].
  right. exists tr1, a, s1, mo1, tr2. auto.
Qed.

Lemma texit_mret {St A} : forall (a : A) (s : St) mo tr, ~ texit st nexit (mret a s) mo tr.
Proof. intros a s mo tr H. exact H. Qed.
Lemma texit_mupd {St} : forall (f : St -> St) s mo tr, ~ texit st nexit (mupd f s) mo tr.
Proof. intros f s mo tr H. exact H. Qed.

End Paths.
End MPaths.
