(** * MgS.Perror —         (minigzip S2, 2026-11-03): musl's perror (0x28958) on cand0003 against
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [GzStdioMg.mg_perror gm_strerrorW msg (ev32 ev)].

    perror(msg): __errno_location (tp - 164, read as C's int: [MgU.MgS.Fopen.ev32]), strerror ([MgS.StrerrorE]), stderr's
    lock word is -1 (no FLOCK), save stderr's mode and locale; when msg is a non-empty C string ([msg_ok]):
    strlen ([MgU.GzH.MuslStr.strlen_spec]), fwrite(msg) ([MgS.FwriteE]), fputc(':'), fputc(' ') ([MgS.Fputc]);
    then strlen + fwrite of the error text, fputc('\n'), the mode / locale restore and return
    ([perror_tail], shared by the NULL, empty and non-empty cases).  The post: memory changed only in
    [lo, sp) and stderr's FILE, stderr at [MgU.MgS.FwriteE.stderr_wfileE], the model state unchanged.
    [perror_proof] takes __towrite's statement; [MgU.P.F_towrite.towrite_proof] closes it. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep SFModel MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslStr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FwriteE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fputc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StrerrorE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition PERROR_DEPTH : Z := 64 + FWRITE_DEPTH.

Lemma sx32_ev32 : forall v : word, sx32 v = wz (ev32 v).
Proof.
  intros v. unfold sx32, ev32. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32 `div` 2) with (2 ^ 31).
  pose proof (Z.mod_pos_bound (bv_unsigned v) (2 ^ 32) ltac:(lia)) as U.
  rewrite Zplus_mod. change (2 ^ 31 mod 2 ^ 32) with (2 ^ 31).
  destruct (bv_unsigned v mod 2 ^ 32 <? 2 ^ 31) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E].
  - rewrite Z.mod_small by lia. lia.
  - replace (bv_unsigned v mod 2 ^ 32 + 2 ^ 31) with ((bv_unsigned v mod 2 ^ 32 - 2 ^ 31) + 1 * 2 ^ 32) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma ev32_range : forall v : word, - 2 ^ 63 <= ev32 v < 2 ^ 63.
Proof.
  intros v. unfold ev32. pose proof (Z.mod_pos_bound (bv_unsigned v) (2 ^ 32) ltac:(lia)) as U.
  destruct (bv_unsigned v mod 2 ^ 32 <? 2 ^ 31); lia.
Qed.

Section Perror.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition perror_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (canary : word) (m : mem) (st : GSt) : unit -> GSt -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ stderr_wfileE m'
    /\ ssp_cells m' canary
    /\ st' = st.

(** perror's message: NULL (then [msg] is empty), or a C string with strlen's slack, outside the stack below [hi]
    and outside stderr's FILE. *)
Definition msg_ok (m : mem) (P : Z) (msg : list Z) (lo hi : Z) : Prop :=
  (P = 0 /\ msg = [])
  \/ ((exists sl, bytes_at usegs m P (map (fun z => Z_to_bv 8 z) msg ++ Z_to_bv 8 0 :: sl)
                  /\ (- (P + zlength msg + 1)) mod 8 <= Z.of_nat (length sl)
                  /\ (P + zlength msg + 1 + Z.of_nat (length sl) <= lo \/ hi <= P)
                  /\ (P + zlength msg + 1 + Z.of_nat (length sl) <= RSTDERR \/ RSTDERR + 232 <= P))
      /\ Forall (fun c => 0 < c < 256) msg /\ zlength msg < 2 ^ 25 /\ 0 < P).

Definition perror_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (lo : Z) (canary ev : word) (msg : list Z),
    tp = wz RATP ->
    stderr_wfileE m ->
    rw_cells usegs m (errno_addr tp) [C4 ev] ->
    rw_cells usegs m (RATP - 48) [C8 (wz (symaddr (Symbols.Ubsan.s___libc + 0x38)%Z))] ->
    msg_ok m (bv_unsigned a0) msg lo (bv_unsigned sp) ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - PERROR_DEPTH -> GLOBALS_TOP <= lo ->
    ssp_cells m canary -> mem_inv usegs m ->
    implM usegs (mg_perror gm_strerrorW msg (ev32 ev)) st
          (perror_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz (symaddr Symbols.Ubsan.s_perror)) fc None m (seg_rom usegs)).

Lemma nonul_of_pos : forall l : list Z, Forall (fun c => 0 < c < 256) l -> ~ In (Z_to_bv 8 0) (map (Z_to_bv 8) l).
Proof.
  intros l H HIn. apply in_map_iff in HIn. destruct HIn as (x & Ex & Hx).
  rewrite Forall_forall in H. specialize (H x Hx).
  apply (f_equal (@bv_unsigned 8)) in Ex. rewrite !Z_to_bv_unsigned in Ex.
  rewrite !bv_wrap_small in Ex by (unfold bv_modulus; cbn; lia). lia.
Qed.

Lemma pos_byte_range : forall l : list Z, Forall (fun c => 0 < c < 256) l -> Forall (fun c => 0 <= c < 256) l.
Proof. intros l H. eapply Forall_impl; [| exact H]. intros a Ha. cbv beta in *. lia. Qed.

(** perror from 0x28a08 on: strlen(strerror text), fwrite of it, fputc('\n'), the mode / locale restore, return. *)
Lemma perror_tail (TW : towrite_stmt) :
  forall (ra sp gp t0 t1 t2 s2 s3 s5 s6 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (st : GSt) (lo : Z) (canary : word)
         (rao s0o s1o s2o s3o s4o s5o s6o : word) (e : Z),
  rw_cells usegs m (bv_unsigned sp + -64) [C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  stk usegs m lo (bv_unsigned sp + -64) -> lo <= bv_unsigned sp - (64 + 240) -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo ->
  stderr_wfileE m -> ssp_cells m canary -> mem_inv usegs m ->
  munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m0 m -> wmono usegs m0 m ->
  evt usegs (implM usegs (stderr_fwrite (gm_strerrorW e);;; stderr_fwrite [10]) st
               (perror_post rao sp gp (wz (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)) s0o s1o s2o s3o s4o s5o s6o s7 s8 s9 s10 s11 F fc lo canary m0 st))
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp (wz (symaddr (Symbols.Ubsan.s_builtin_tls + 0xc8)%Z)) t0 t1 t2 (wz (symaddr Symbols.Ubsan.s___stderr_FILE)) (wz (GZ_ERRMSGSTR + gm_strerr_offW e))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (symaddr (Symbols.Ubsan.s_perror + 0xb0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until e. intros FR ST LO GLO W0 SSP MI MU WM.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  destruct W0 as (flags & mode & W & tail & FC & FL40 & HW).
  unfold file_cells in FC.
  pose proof (strerr_text m e MI) as (sl & TB & TPAD).
  pose proof (gm_strerr_offW_range e) as OR. pose proof (gm_strerrorW_nonempty e) as NE.
  pose proof (gm_strerrorW_len e) as TL. pose proof (gm_strerrorW_bytes e) as TBY.
  unfold GZ_ERRMSGSTR in *.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  step. step.
  eapply evt_cut.
  { apply strlen_spec with (str := gz_bytes (gm_strerrorW e)) (slack := sl);
      [ rewrite unsigned_lit by lia; exact TB | apply nonul_of_pos; exact TBY
      | rewrite unsigned_lit by lia; unfold gz_bytes; rewrite length_map; exact TPAD | exact MI ]. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1
                        & -> & MU1 & WM1 & MI1 & TB1).
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0xb8)%Z)) by (cbn; lia).
  rewrite unsigned_lit in TB1 by lia.
  transport_after_call usegs m m1 MU1 WM1.
  clear MU1 WM1 MI. rename MI1 into MI.
  do 5 step.
  assert (TB2 : bytes_at usegs m1 ((symaddr Symbols.Ubsan.s_errmsgstr) + gm_strerr_offW e) (map (fun z => Z_to_bv 8 z) (gm_strerrorW e))).
  { apply bytes_at_app in TB1. exact (proj1 TB1). }
  apply evt_done. apply implM_bind_cps.
  eapply implM_post_evt''.
  { eapply (@fwrite_diagE_proof GSt TW) with (lo := lo) (canary := canary) (s := gm_strerrorW e);
      [ apply stderr_wfileE_wfile0; exists flags, mode, W, tail; split; [exact FC | split; [exact FL40 | exact HW]]
      | rewrite unsigned_lit by lia; exact TB2
      | apply pos_byte_range; exact TBY
      | unfold zlength, zlen in *; lia
      | unfold zlength, gz_bytes; rewrite length_map; reflexivity
      | reflexivity | reflexivity
      | rewrite ESP; exact ST | rewrite ESP; unfold FWRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
      | rewrite unsigned_lit by lia; unfold zlength, zlen in *; lia
      | rewrite unsigned_lit by lia; unfold zlength, zlen in *; lia
      | split; [exact GOT | exact GUARD] | exact MI ]. }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                   & m2 & -> & MU2 & WM2 & MI2 & ST2 & W2 & SSP2 & ->).
  rewrite ESP in MU2, ST2.
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0xcc)%Z)) by (cbn; lia).
  transport_after_call usegs m1 m2 MU2 WM2.
  clear MU2 WM2.
  do 3 step.
  apply evt_done.
  eapply implM_post_evt''.
  { eapply (@fputc_proof GSt TW) with (lo := lo) (canary := canary) (c := 10);
      [ exact W2 | lia | reflexivity | reflexivity
      | rewrite ESP; exact ST2 | rewrite ESP; unfold FPUTC_DEPTH, STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
      | exact SSP2 | exact MI2 ]. }
  cbv beta. intros [] st3 ms3 PO3.
  destruct PO3 as (t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4'''
                   & t5''' & t6''' & m3 & -> & MU3 & WM3 & MI3 & ST3 & W3 & SSP3 & ->).
  rewrite ESP in MU3, ST3.
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0xd8)%Z)) by (cbn; lia).
  transport_after_call usegs m2 m3 MU3 WM3.
  clear MU3 WM3.
  destruct W3 as (flags3 & mode3 & W3 & tail3 & FC3 & FL3 & HW3).
  destruct SSP3 as [GOT3 GUARD3]. unfold got_ssp, ssp_guard in GOT3, GUARD3.
  unfold file_cells in FC3.
  do 2 step.
  step. try if_lit.
  do 10 step.
  release_frame FR ST3 (bv_unsigned sp).
  apply evt_done. unfold perror_post.
  do 16 eexists.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI3|]. split; [exact ST3|].
  split.
  { lazymatch type of FC3 with rw_cells ?sg ?mm ?A ?cs =>
      let pre := eval cbv [firstn] in (firstn 23 cs) in
      let mid := eval cbv [skipn] in (skipn 23 cs) in
      pose proof (rw_cells_merge sg mm A pre mid [] ltac:(rewrite app_nil_r; exact FC3)) as FC4 end.
    cbn [cells_size csize cells_bytes cbytes Nat.add app] in FC4.
    exists flags3, s6, W3, (firstn 72 tail3 ++ (le8 s5 ++ [])). split; [| split; [exact FL3 | exact HW3]].
    unfold file_cells. exact FC4. }
  split; [split; [exact GOT3 | exact GUARD3] | reflexivity].
Qed.

Theorem perror_proof (TW : towrite_stmt) : perror_stmt.
Proof.
  unfold perror_stmt. intros until msg. intros -> W0 ERR LOC MSG ST LO GLO SSP MI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold PERROR_DEPTH, FWRITE_DEPTH, GLOBALS_TOP in *.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  destruct W0 as (flags & mode & W & tail & FC & FL40 & HW).
  unfold file_cells in FC.
  change (errno_addr (wz RATP)) with (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) in ERR.
  change (RATP - 48) with (symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) in LOC.
  pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold mg_perror.
  apply implM_bind_cps.
  eapply (implM_evt usegs). 2:{ intros ms' H; exact H. } cbv beta.
  carve_frame 64%nat ST.
  unfold RATP.
  do 9 step.
  step.
  do 4 step.
  step.
  rewrite sx32_ev32.
  step.
  eapply evt_cut.
  { apply strerror_evt; [exact MI | exact LOC | apply ev32_range]. }
  cbv beta. intros ms1 (a0' & a1' & a2' & -> & ->).
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0x34)%Z)) by (cbn; lia).
  do 2 step.
  step.
  step.
  step. if_lit.
  step.
  step.
  step.
  destruct MSG as [[P0 ->] | ((sl & MB & MPAD & MD1 & MD2) & MF & ML & MP)].
  { assert (EA0 : a0 = wz 0) by (rewrite <- (Z_to_bv_bv_unsigned a0), P0; reflexivity). subst a0.
    step. try if_lit.
    apply evt_done. change (zlen (@nil Z) =? 0) with true. cbv iota. apply implM_ret. cbv beta.
    eapply (perror_tail TW);
      [ exact FR | exact ST | exact LO | exact GLO
      | exists flags, mode, W, tail; split; [exact FC | split; [exact FL40 | exact HW]]
      | split; [exact GOT | exact GUARD] | exact MI | exact MU | exact WM ]. }
  eapply (bytes_at_transport usegs _ m m1) in MB;
    [| exact MU | cbv [disjoint_from fst snd]; rewrite ?length_app, ?length_map; cbn [length]; unfold zlength in *; lia].
  step. if_cases Hz; zify_cond Hz.
  1:{ exfalso. clear - Hz MP. lia. }
  pose proof (bytes_at_ov_read usegs m1 _ _ 0 1 MB ltac:(rewrite length_app; cbn [length]; lia)) as RD0.
  cbv delta [wa] in RD0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in RD0.
  destruct msg as [|c msg'].
  - cbn [firstn skipn map app] in RD0.
    step. step. try if_lit.
    apply evt_done. change (zlen (@nil Z) =? 0) with true. cbv iota. apply implM_ret. cbv beta.
    eapply (perror_tail TW);
      [ exact FR | exact ST | exact LO | exact GLO
      | exists flags, mode, W, tail; split; [exact FC | split; [exact FL40 | exact HW]]
      | split; [exact GOT | exact GUARD] | exact MI | exact MU | exact WM ].
  - cbn [firstn skipn map app] in RD0.
    step. step. if_cases Hc; zify_cond Hc.
    1:{ exfalso. inversion MF as [|? ? Hc0 _]. clear - Hc Hc0.
        rewrite !Z_to_bv_unsigned in Hc. unfold bv_wrap, bv_modulus in Hc. cbn [Z.of_N] in Hc.
        rewrite (Z.mod_small c) in Hc by lia. rewrite Z.mod_small in Hc by lia. lia. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
    assert (LMS : Z.of_nat (length (map (fun z => Z_to_bv 8 z) (c :: msg'))) = zlength (c :: msg'))
      by (rewrite length_map; reflexivity).
    (* strlen(msg) *)
    step. step.
    eapply evt_cut.
    { apply strlen_spec with (str := map (fun z => Z_to_bv 8 z) (c :: msg')) (slack := sl);
        [ exact MB | apply nonul_of_pos; exact MF | rewrite LMS; exact MPAD | exact MI ]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2
                          & -> & MU1 & WM1 & MI1 & MB1).
    rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0x7c)%Z)) by (cbn; lia).
    transport_after_call usegs m1 m2 MU1 WM1.
    clear MU1 WM1 MI. rename MI1 into MI.
    (* fwrite(msg, len, 1, stderr) *)
    do 7 step.
    assert (MB2 : bytes_at usegs m2 (bv_unsigned a0) (map (fun z => Z_to_bv 8 z) (c :: msg'))).
    { apply bytes_at_app in MB1. exact (proj1 MB1). }
    apply evt_done. change (zlen (c :: msg') =? 0) with false. cbv iota.
    apply implM_bind_cps.
    eapply implM_post_evt''.
    { eapply (@fwrite_diagE_proof GSt TW) with (lo := lo) (canary := canary) (s := c :: msg');
        [ apply stderr_wfileE_wfile0; exists flags, mode, W, tail; split; [exact FC | split; [exact FL40 | exact HW]]
        | exact MB2
        | apply pos_byte_range; exact MF
        | unfold zlength in *; cbn [length] in *; lia
        | rewrite LMS; reflexivity
        | reflexivity | reflexivity
        | rewrite ESP; exact ST | rewrite ESP; unfold FWRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | unfold zlength in *; lia
        | unfold zlength in *; lia
        | split; [exact GOT | exact GUARD] | exact MI ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a0'' & a1''' & a2''' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                     & t6'' & m3 & -> & MU2 & WM2 & MI2 & ST2 & W2 & SSP2 & ->).
    rewrite ESP in MU2, ST2.
    rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0x98)%Z)) by (cbn; lia).
    transport_after_call usegs m2 m3 MU2 WM2.
    clear MU2 WM2.
    (* fputc(':', stderr) *)
    do 3 step.
    apply evt_done. apply implM_bind_cps.
    eapply implM_post_evt''.
    { eapply (@fputc_proof GSt TW) with (lo := lo) (canary := canary) (c := 58);
        [ exact W2 | lia | reflexivity | reflexivity
        | rewrite ESP; exact ST2 | rewrite ESP; unfold FPUTC_DEPTH, STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | exact SSP2 | exact MI2 ]. }
    cbv beta. intros [] st3 ms3 PO3.
    destruct PO3 as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & u14
                     & m4 & -> & MU3 & WM3 & MI3 & ST3 & W3 & SSP3 & ->).
    rewrite ESP in MU3, ST3.
    rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0xa4)%Z)) by (cbn; lia).
    transport_after_call usegs m3 m4 MU3 WM3.
    clear MU3 WM3.
    (* fputc(' ', stderr) *)
    do 3 step.
    apply evt_done.
    eapply implM_post_evt''.
    { eapply (@fputc_proof GSt TW) with (lo := lo) (canary := canary) (c := 32);
        [ exact W3 | lia | reflexivity | reflexivity
        | rewrite ESP; exact ST3 | rewrite ESP; unfold FPUTC_DEPTH, STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | exact SSP3 | exact MI3 ]. }
    cbv beta. intros [] st4 ms4 PO4.
    destruct PO4 as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14
                     & m5 & -> & MU4 & WM4 & MI4 & ST4 & W4 & SSP4 & ->).
    rewrite ESP in MU4, ST4.
    rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s_perror + 0xb0)%Z)) by (cbn; lia).
    transport_after_call usegs m4 m5 MU4 WM4.
    clear MU4 WM4.
    eapply (perror_tail TW);
      [ exact FR | exact ST4 | exact LO | exact GLO | exact W4 | exact SSP4 | exact MI4 | exact MU | exact WM ].
Qed.
End Perror.
