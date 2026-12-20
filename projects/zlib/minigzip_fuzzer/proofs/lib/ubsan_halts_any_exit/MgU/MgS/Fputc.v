(** * MgS.Fputc —         (minigzip S2, 2026-11-03): musl's fputc(c, stderr) (0x28a94) for perror, against
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [stderr_fwrite [c]].

    stderr's lock word is -1 and its lbf is -1, so fputc goes straight to the putc_unlocked test: wpos = wend
    ([MgU.MgS.FwriteE.stderr_wfileE]: W = 0 fresh or W = buf, stderr has no buffer), so it tail-calls __overflow
    (0x28be8).  __overflow keeps c at sp + 7 (the frame's byte 7, carved as its own cell); a fresh stderr
    (wend = 0) goes through __towrite (0x28888: wbase = wpos = wend = buf); then f->write = __stdio_write
    (0x280f8, [MgU.P.F_stdio_write.stdio_write_proof]) writes the one byte at sp + 7: one write of [c].  The post
    is [stderr_wfileE] at W = buf. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ITree Nodes Decode SysStep SFModel MonadX Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwritex_gen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FwriteE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition FPUTC_DEPTH : Z := 48 + STDIO_WRITE_DEPTH.

Section Fputc.
  Context {St : Type}.

  Definition fputc_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ stderr_wfileE m'
      /\ ssp_cells m' canary
      /\ st' = st.

  Definition fputc_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word) (c : Z),
      stderr_wfileE m -> 0 <= c < 256 ->
      a0 = Z_to_bv 64 c -> a1 = Z_to_bv 64 RSTDERR ->
      stk usegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - FPUTC_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv usegs m ->
      implM usegs (stderr_fwrite [c] : M St unit) st
            (fputc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_fputc)) fc None m (seg_rom usegs)).
End Fputc.

Lemma zext8_small : forall c, 0 <= c < 256 ->
  Z_to_bv 64 (Z.land (bv_unsigned (Z_to_bv 64 c)) 255) = Z_to_bv 64 c.
Proof.
  intros c Hc. rewrite unsigned_lit by lia. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma zxb_wz : forall c, 0 <= c < 256 -> zxb (Z_to_bv 8 c) = Z_to_bv 64 c.
Proof.
  intros c Hc. unfold zxb. f_equal. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  unfold bv_modulus. cbn. lia.
Qed.

Theorem fputc_proof {St : Type} (TW : towrite_stmt) : @fputc_stmt St.
Proof.
  unfold fputc_stmt. intros until c. intros W0 HC -> -> ST LO GLO SSP MI.
  destruct W0 as (flags & mode & W & tail & FC & FL40 & HW).
  pose proof (land8_of_land40 _ FL40) as FL8.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold FPUTC_DEPTH, STDIO_WRITE_DEPTH, GLOBALS_TOP in *.
  destruct SSP as [GOT GUARD]. unfold got_ssp, ssp_guard in GOT, GUARD.
  unfold stderr_fwrite. change (0 <? zlength [c]) with true. cbv iota.
  pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold file_cells in FC.
  eapply (implM_evt usegs). 2:{ intros ms' H; exact H. } cbv beta.
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB usegs m (bv_unsigned sp + -48) [] 48 junk [] [7; 1; 40]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  destruct HW as [-> | ->].
  2:{
    do 2 step. if_lit.
    do 2 step.
    rewrite (zext8_small c HC).
    step. if_cases Hr; zify_cond Hr.
    1:{ exfalso. clear - Hr HC.
        let v := eval vm_compute in (bv_unsigned (sx32 (Z_to_bv 64 4294967295))) in
        change (bv_unsigned (sx32 (Z_to_bv 64 4294967295))) with v in Hr. lia. }
    rewrite <- (zxb_wz c HC).
    do 3 step. if_lit.
    do 3 step.
    do 5 step.
    do 2 step.
    do 2 step.
    do 2 step.
    rewrite le1_zxb. mem_after_store_fast.
    step. if_lit.
    step. step. if_lit.
    do 5 step.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    assert (FC' : rw_cells usegs m1 RSTDERR (file_cells flags (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) ((symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) + zlength (@nil Z)) (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode 0xffffffff tail)).
    { unfold file_cells, zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r. exact FC. }
    assert (SRC : bytes_at usegs m1 (bv_unsigned sp + -41) (to_bytes [c])).
    { pose proof FR as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [L7 _].
      pose proof (rw_cells_bytes_at _ _ _ _ FR) as FB. cbn [cells_bytes cbytes] in FB.
      apply bytes_at_app in FB. destruct FB as [_ FB]. rewrite L7 in FB.
      apply (proj1 (bytes_at_app usegs m1 _ [Z_to_bv 8 c] _)) in FB. destruct FB as [FB _].
      replace (bv_unsigned sp + -41) with (bv_unsigned sp + -48 + Z.of_nat 7) by lia. exact FB. }
    apply evt_done.
    eapply implM_post_evt''.
    { eapply (@stdio_write_proof St) with (lo := lo) (S := bv_unsigned sp + -41) (canary := canary) (buf := []) (fd := 2) (s := [c]);
        [ exact FC' | apply bytes_at_nil; clear; lia | exact SRC
        | reflexivity | reflexivity | reflexivity
        | right; reflexivity
        | rewrite ESP; exact ST | rewrite ESP; unfold STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | split; [exact GOT | exact GUARD] | exact MI
        | .. ].
      all: try (right; rewrite ?ESP; unfold zlength; cbn [length Z.of_nat]; lia).
      all: try (rewrite ?ESP; unfold got_ssp, ssp_guard, zlength; cbn [length Z.of_nat]; lia). }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                     & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    rewrite ESP in MU2, ST2. unfold STDIO_WRITE_DEPTH in MU2.
    rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s___overflow + 0x58)%Z)) by (cbn; lia).
    destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -48)
                    [CB 7 (firstn 7 junk); C1 (Z_to_bv 8 c); C8 canary; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport usegs _ m1 m2); [exact FR | exact MU2 | exact WM2 | cbn; lia]. }
    clear FR. unfold file_cells in FC2. unfold zlength. cbn [length Z.of_nat].
    step. if_lit.
    do 5 step.
    rewrite bv_eqb_refl'. if_lit.
    do 6 step.
    release_frame FR2 ST2 (bv_unsigned sp).
    apply evt_done. unfold fputc_post.
    do 16 eexists.
    split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2); [exact MU|].
             eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia. }
    split. { eapply wmono_trans; [exact WM | exact WM2]. }
    split; [exact MI2|]. split; [exact ST2|].
    split.
    { exists flags, mode, (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z), tail. split; [| split; [exact FL40 | right; reflexivity]].
      unfold file_cells. rewrite ?Z.add_0_r in FC2. exact FC2. }
    split; [split; [exact GOT2 | exact GUARD2] | reflexivity]. }
  (* W = 0: __overflow calls __towrite, then the same write *)
  do 2 step. if_lit.
  do 2 step.
  rewrite (zext8_small c HC).
  step. if_cases Hr; zify_cond Hr.
  1:{ exfalso. clear - Hr HC.
      let v := eval vm_compute in (bv_unsigned (sx32 (Z_to_bv 64 4294967295))) in
      change (bv_unsigned (sx32 (Z_to_bv 64 4294967295))) with v in Hr. lia. }
  rewrite <- (zxb_wz c HC).
  do 3 step. if_lit.
  do 3 step.
  do 5 step.
  do 2 step.
  do 2 step.
  do 2 step.
  rewrite le1_zxb. mem_after_store_fast.
  step. if_lit.
  do 3 step.
  eapply evt_cut.
  { eapply (TW _ (Z_to_bv 64 (bv_unsigned sp + -48))) with (buf := (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z)) (bufsize := 0);
      [ rewrite unsigned_lit by lia; exact FC | exact FL8 | lia | lia | lia | exact MI ]. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode' & mt
                        & -> & MU1 & WM1 & MI1 & FC1).
  rewrite unsigned_lit in MU1, FC1 by lia.
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s___overflow + 0x70)%Z)) by (cbn; lia).
  transport_after_call usegs m1 mt MU1 WM1.
  clear MI. rename MI1 into MI. unfold file_cells in FC1. rewrite ?Z.add_0_r in FC1.
  step. if_lit.
  do 5 step. if_lit.
  step.
  do 5 step.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (FC' : rw_cells usegs mt RSTDERR (file_cells flags (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) ((symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) + zlength (@nil Z)) (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) F_STDIO_WRITE (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z) 0 2 mode' 0xffffffff tail)).
  { unfold file_cells, zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r. exact FC1. }
  assert (SRC : bytes_at usegs mt (bv_unsigned sp + -41) (to_bytes [c])).
  { pose proof FR as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [L7 _].
    pose proof (rw_cells_bytes_at _ _ _ _ FR) as FB. cbn [cells_bytes cbytes] in FB.
    apply bytes_at_app in FB. destruct FB as [_ FB]. rewrite L7 in FB.
    apply (proj1 (bytes_at_app usegs mt _ [Z_to_bv 8 c] _)) in FB. destruct FB as [FB _].
    replace (bv_unsigned sp + -41) with (bv_unsigned sp + -48 + Z.of_nat 7) by lia. exact FB. }
  apply evt_done.
  eapply implM_post_evt''.
  { eapply (@stdio_write_proof St) with (lo := lo) (S := bv_unsigned sp + -41) (canary := canary) (buf := []) (fd := 2) (s := [c]);
      [ exact FC' | apply bytes_at_nil; clear; lia | exact SRC
      | reflexivity | reflexivity | reflexivity
      | right; reflexivity
      | rewrite ESP; exact ST | rewrite ESP; unfold STDIO_WRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
      | split; [exact GOT | exact GUARD] | exact MI
      | .. ].
    all: try (right; rewrite ?ESP; unfold zlength; cbn [length Z.of_nat]; lia).
    all: try (rewrite ?ESP; unfold got_ssp, ssp_guard, zlength; cbn [length Z.of_nat]; lia). }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                   & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
  rewrite ESP in MU2, ST2. unfold STDIO_WRITE_DEPTH in MU2.
  rewrite (ret_pc_even (symaddr (Symbols.Ubsan.s___overflow + 0x58)%Z)) by (cbn; lia).
  destruct SSP2 as [GOT2 GUARD2]. unfold got_ssp, ssp_guard in GOT2, GUARD2.
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -48)
                  [CB 7 (firstn 7 junk); C1 (Z_to_bv 8 c); C8 canary; C8 s2; C8 s1; C8 s0; C8 ra]).
  { eapply (rw_cells_transport usegs _ mt m2); [exact FR | exact MU2 | exact WM2 | cbn; lia]. }
  clear FR. unfold file_cells in FC2. unfold zlength. cbn [length Z.of_nat].
  step. if_lit.
  do 5 step.
  rewrite bv_eqb_refl'. if_lit.
  do 6 step.
  release_frame FR2 ST2 (bv_unsigned sp).
  apply evt_done. unfold fputc_post.
  do 16 eexists.
  split; [reflexivity|].
  split. { apply (munch_trans _ m mt m2); [exact MU|].
           eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear - LO GLO RSP; intros; lia. }
  split. { eapply wmono_trans; [exact WM | exact WM2]. }
  split; [exact MI2|]. split; [exact ST2|].
  split.
  { exists flags, mode', (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30820)%Z), tail. split; [| split; [exact FL40 | right; reflexivity]].
    unfold file_cells. rewrite ?Z.add_0_r in FC2. exact FC2. }
  split; [split; [exact GOT2 | exact GUARD2] | reflexivity].
Qed.
