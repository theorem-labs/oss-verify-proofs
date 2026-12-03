(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
Section Segments.
  Variables (RNG : footprint) (m : word -> option byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32).

  Variables (f q v : Z) (oldTag old10 old24 : byte) (oldErr : word).

  Lemma ser_gz_dispatchSAU :
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG (fun ms => exists disp : word, ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz ((addr! (AddrAUS.f_dsl_serialize + 0x678)))) disp a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz ((addr! (AddrAUS.a_dsl_serialize_4 + 16)))) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x678))) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (5)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (4)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x184))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    zstep. try if_false. do 7 zstep. apply evtF_done. eexists. reflexivity.
  Qed.

  Lemma ser_gz_tagSAU :
    mem_inv psegsAUS m ->
    0 <= f ->
    f + 288 < 2^64 ->
    0 <= q ->
    q+36 < 2^64 ->
    q+36 <= f \/ f+288 <= q ->
    rw_cells psegsAUS m (f+80) [C1 oldTag] ->
    rw_cells psegsAUS m (f+192) [C4 oldErr] ->
    rw_cells psegsAUS m (q+10) [C1 old10] ->
    rw_cells psegsAUS m (q+24) [C1 old24] ->
    rng RNG (f) 288 ->
    rng RNG (q) 36 ->
    evtF psegsAUS RNG (fun ms => exists m', ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6a8)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (f+80)) (wz (1)) a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 (wz (f+192)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_bytes) fc None m' (seg_rom psegsAUS)) /\
        munch [(q+24,q+25);(f+192,f+196);(q+10,q+11);(f+80,f+81)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ rw_cells psegsAUS m' (f+80) [C1 (Z_to_bv 8 71)] /\ rw_cells psegsAUS m' (f+192) [C4 (wz 0)] /\ rw_cells psegsAUS m' (q+10) [C1 (Z_to_bv 8 1)] /\ rw_cells psegsAUS m' (q+24) [C1 (Z_to_bv 8 4)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) (wz (f)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x678))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+24,q+25);(f+192,f+196);(q+10,q+11);(f+80,f+81)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 12 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store). apply evtF_done. eexists; split; [reflexivity|]. repeat first [assumption | split].
  Qed.

  Lemma ser_gz_lengthSAU :
    mem_inv psegsAUS m ->
    0 <= q ->
    q+36 < 2^64 ->
    rw_cells psegsAUS m (q+10) [C1 old10] ->
    rng RNG (q+10) 1 ->
    evtF psegsAUS RNG (fun ms => exists m', ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6bc)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (v mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m' (seg_rom psegsAUS)) /\
        munch [(q+10,q+11)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ rw_cells psegsAUS m' (q+10) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6a8))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+10,q+11)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 5 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store). apply evtF_done. eexists; split; [reflexivity|]. repeat first [assumption | split].
  Qed.

  Lemma ser_gz_eof_callSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6c4)))) sp gp tp t0 t1 t2 s0 s1 s5 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_gzeof) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6bc))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 2 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_tell_callSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6e8)))) sp gp tp t0 t1 t2 s0 s1 s5 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_gztell) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e0))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 2 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_error_callSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x710)))) sp gp tp t0 t1 t2 s0 s1 s5 s7 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x704))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 3 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_string_callSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x73c)))) sp gp tp t0 t1 t2 s0 s1 s4 s6 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_str) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x730))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 3 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_eof_lowSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6d4)))) sp gp tp t0 t1 t2 s0 s1 s4 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 a0 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6c4))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 4 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_eof_highSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6e0)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (Z.shiftr (bv_signed (wz v)) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6d4))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 3 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_tell_lowSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x6f8)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (v mod 2^64 + 0))) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (v)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e8))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 4 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_tell_highSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x704)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (Z.shiftr (bv_signed (wz v)) 32)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (v)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6f8))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 3 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_error_highSAU :
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x730)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (Z.shiftr (bv_signed (wz v)) 31)) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (v)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (v)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x724))) fc None m (seg_rom psegsAUS)).
  Proof.
    do 3 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_error_lowSAU :
    mem_inv psegsAUS m ->
    rw_cells psegsAUS m (f+192) [C4 oldErr] ->
    rng RNG (f+192) 4 ->
    evtF psegsAUS RNG (fun ms => ms = (MS (mkR (wz ((addr! (AddrAUS.f_dsl_serialize + 0x724)))) sp gp tp t0 t1 t2 s0 s1 s4 (wz (bv_swrap 32 (bv_unsigned oldErr))) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (bv_swrap 32 (bv_unsigned oldErr))) a0 (wz (f+192)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz (f+192)) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x710))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    do 5 zstep. apply evtF_done. reflexivity.
  Qed.

  Lemma ser_gz_releaseSAU :
    mem_inv psegsAUS m ->
    0 <= q ->
    q+36 < 2^64 ->
    rw_cells psegsAUS m (q+24) [C1 old24] ->
    rng RNG (q+24) 1 ->
    evtF psegsAUS RNG (fun ms => exists m', ms = (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 (wz (0)) s5 s6 s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x784))) fc None m' (seg_rom psegsAUS)) /\
        munch [(q+24,q+25)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ rw_cells psegsAUS m' (q+24) [C1 (Z_to_bv 8 (-8))])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (q)) s3 s4 s5 s6 s7 (wz (-8)) s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAUS.f_dsl_serialize + 0x73c))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros.
    pose proof (munch_refl [(q+24,q+25)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 3 (zstep; try rewrite ShadowKitA.le1_Z; try mem_after_store). apply evtF_done. eexists; split; [reflexivity|]. repeat first [assumption | split].
  Qed.

End Segments.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.

Definition gz_frame_presSAU W m m' := forall a cs,
  rw_cells psegsAUS m a cs -> disjoint_from W a (Z.of_nat (cells_size cs)) -> rw_cells psegsAUS m' a cs.
Section QueryCalls.
  Context {rc : runConstT}.

  Lemma ser_gz_eof_returnSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode past lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (x23 : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gzeof_cells psegsAUS m p mode past /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p))) ->
    (forall (m' : word -> option byte) (y11 y12 y13 : word),
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
        gz_frame_presSAU [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' ->
       evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6c4))) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gzeof_val p mode past)) y11 y12
                                   y13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (ret_pc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6c4)))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6bc))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x23. intros MI ST ROOM LO RST RI ARG K.
    eapply evtF_cut; [apply ser_gz_eof_callSAU|]. intros ms ->.
    eapply (GzqLeafPfAU.gzeof_stmtSAU_proof RNG Q p mode past lo); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_tell_returnSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode past pos skip lo : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (x23 : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gztell_cells psegsAUS m p mode past pos skip /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p)
               /\ pos + skip <= GzBoundS.GZ_OFF_MAX /\ - 2 ^ 63 < pos + skip)) ->
    (forall (m' : word -> option byte) (y11 y12 y13 y14 : word),
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
        gz_frame_presSAU [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' ->
       evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e8))) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (gztell_val p mode past pos skip)) y11 y12
                                   y13 y14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              F (ret_pc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e8)))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e0))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x23. intros MI ST ROOM LO RST RI ARG K.
    eapply evtF_cut; [apply ser_gz_tell_callSAU|]. intros ms ->.
    eapply (GzqLeafPfAU.gztell_stmtSAU_proof RNG Q p mode past pos skip lo); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_error_returnSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q mode err msg lo : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (bv_unsigned x2) -> lo + 16 <= bv_unsigned x2 -> ATOP <= lo ->
    rng RNG lo (bv_unsigned x2 - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p = 0 \/ (gzerror_cells psegsAUS m p mode err msg /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= p))) ->
    (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\ (exists w, rw_cells psegsAUS m q [C4 w])
               /\ q mod 4 = 0 /\ shz psegsAUS m q 4 /\ amem_rng q 4
               /\ rng RNG q 4 /\ rng RNG (shadow_of q) (Z.of_nat (nshz q 4))
               /\ (q + 4 <= p \/ p + 248 <= q)
               /\ (q + 4 <= bv_unsigned x2 - 16 \/ bv_unsigned x2 <= q))) ->

    (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 : word), gzerror_stores p mode q = false ->
       munch [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
        gz_frame_presSAU [(bv_unsigned x2 - 16, bv_unsigned x2)] m m' ->
       evtF psegsAUS RNG Q
         (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x710))) x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg))
                  y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 (wz p) x22 (wz q) x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc (wz (addr! (AddrAUS.f_dsl_serialize + 0x710)))) fc None m' (seg_rom psegsAUS))) ->

    (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 y16 : word), gzerror_stores p mode q = true ->
       rw_cells psegsAUS m' q [C4 (Z_to_bv 64 err)] ->
       munch [(q, q + 4); (bv_unsigned x2 - 16, bv_unsigned x2)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned x2) ->
        gz_frame_presSAU [(q, q + 4); (bv_unsigned x2 - 16, bv_unsigned x2)] m m' ->
       evtF psegsAUS RNG Q
         (MS (mkR (wz (addr! (AddrAUS.f_dsl_serialize + 0x710))) x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg))
                  y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 (wz p) x22 (wz q) x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc (wz (addr! (AddrAUS.f_dsl_serialize + 0x710)))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 (wz q) x24 x25 x26 x27 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x704))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros MI ST ROOM LO RST RI ARG ERR K0 K1.
    eapply evtF_cut; [apply ser_gz_error_callSAU|]. intros ms ->.
    eapply (GzqLeafPfAU.gzerror_stmtSAU_proof RNG Q p q mode err msg lo); try eassumption.
    - intros. eapply K0; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
    - intros. eapply K1; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

End QueryCalls.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU A_serbytesFW A_serKeptA A_serStrAW A_vnvA.
Section ScalarCalls.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Local Open Scope Z_scope.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Definition gz_scalar_preSAU (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) : Prop :=
    S mod 8 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S /\ S + 20 <= 2^47 /\ QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB /\
    sp <= S /\ sp mod 32 = 0 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo /\ lo + W <= sp /\ 8320 <= W /\ (sp - W) mod 32 = 0 /\ sp <= 2^47 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] /\
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) L RNG st LB m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) /\
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp W /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 0 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m QS (repeat (Z_to_bv 8 0) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m S s /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG QS 3.
  Definition gz_scalar_contSAU (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
     (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) L RNG st LB m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' sp W ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsAUS m' QS (repeat (Z_to_bv 8 0) 3) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m' S (s ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.ser_u32 v) ->
       gz_frame_presSAU (A_vnvA.vnv_entW L lo sp ++ [(S,S+20)]) m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                            F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS))).
  Lemma ser_gz_eof_low_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> gz_scalar_contSAU L st LB RNG S QS sp lo W s m (v) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6d4))) gp s0 s1 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6c4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_eof_lowSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (v) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_eof_high_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> gz_scalar_contSAU L st LB RNG S QS sp lo W s m (Z.shiftr (bv_signed (wz v)) 31) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e0))) gp s0 s1 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6d4))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_eof_highSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (Z.shiftr (bv_signed (wz v)) 31) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_tell_low_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> gz_scalar_contSAU L st LB RNG S QS sp lo W s m (bv_swrap 32 (v mod 2^64 + 0)) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6f8))) gp s0 s1 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6e8))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_tell_lowSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (bv_swrap 32 (v mod 2^64 + 0)) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_tell_high_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> gz_scalar_contSAU L st LB RNG S QS sp lo W s m (Z.shiftr (bv_signed (wz v)) 32) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x704))) gp s0 s1 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6f8))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_tell_highSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (Z.shiftr (bv_signed (wz v)) 32) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_error_low_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (f : Z) (errw : word) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> rw_cells psegsAUS m (f+192) [C4 errw] -> rng RNG (f+192) 4 ->
    gz_scalar_contSAU L st LB RNG S QS sp lo W s m (bv_swrap 32 (bv_unsigned errw)) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x724))) gp s0 s1 s2 s3 (wz S) (wz (bv_swrap 32 (bv_unsigned errw))) a0 (wz (f+192)) s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) s5 s6 (wz (f+192)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x710))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE CELL SLOT K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_error_lowSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (bv_swrap 32 (bv_unsigned errw)) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_error_high_returnSAU : forall (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ABase.ablock) (RNG : footprint) (S QS sp lo W : Z) (s : list Z) (m : word -> option byte) (v : Z) (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU L st LB RNG S QS sp lo W s m -> gz_scalar_contSAU L st LB RNG S QS sp lo W s m (Z.shiftr (bv_signed (wz v)) 31) Q F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x730))) gp s0 s1 s2 s3 (wz S) (wz v) s6 s7 s8 s9 s10 s11 ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz S) (wz v) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x724))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE K. unfold gz_scalar_preSAU in PRE. do 29 (let H := fresh in destruct PRE as [H PRE]).
    eapply evtF_cut; [eapply ser_gz_error_highSAU; eassumption|]. intros ms ->.
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (Z.shiftr (bv_signed (wz v)) 31) sp lo W s m); try eassumption.
    intros. eapply K; try eassumption. unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.

End ScalarCalls.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A A_serbytesF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Section StoreJoins.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Local Open Scope Z_scope.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Let tw (q f : Z) := [(q+24,q+25);(f+192,f+196);(q+10,q+11);(f+80,f+81)].
  Let lw (q : Z) := [(q+10,q+11)].

  Local Lemma gz_store_baseSAU : forall D m m',
    shbase_ok psegsAUS m -> munch D m m' -> wmono psegsAUS m m' ->
    disjoint_from D A_SHGOT 8 -> disjoint_from D A_SHVAR 8 -> shbase_ok psegsAUS m'.
  Proof.
    intros D m m' [G V] MU WM DG DV. split; eapply rw_cells_transport; eassumption.
  Qed.

  Lemma ser_gz_tag_returnSAU : forall RNG (sp S lo f q tr : Z) (acc : list Z)
    (m : word -> option byte) (oldTag old10 old24 : byte) (oldErr : word)
    (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    mem_inv psegsAUS m -> 0 <= f -> f+288 < 2^64 -> 0 <= q -> q+36 < 2^64 ->
    q+36 <= f \/ f+288 <= q -> f mod 8 = 0 -> q = shadow_of f -> f+81 <= 2^47 ->
    rw_cells psegsAUS m (f+80) [C1 oldTag] -> rw_cells psegsAUS m (f+192) [C4 oldErr] ->
    rw_cells psegsAUS m (q+10) [C1 old10] -> rw_cells psegsAUS m (q+24) [C1 old24] ->
    rng RNG f 288 -> rng RNG q 36 ->
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S+20 <= 2^47 ->
    rw_cells psegsAUS m S [C8 (wz (DslBytes.fnv64 acc)); C8 (wz (Prelim.zlength acc)); C4 (wz tr)] ->
    0 <= Prelim.zlength acc <= 4194304 -> bytes_at psegsAUS m (shadow_of S) (repeat (Z_to_bv 8 0) 3) ->
    (f+80+1 <= S \/ S+20 <= f+80) -> stk psegsAUS m lo sp -> AddrAUS.img_hi <= lo ->
    lo+16 <= sp -> ATOP <= lo -> (sp <= S \/ S+20 <= lo) -> (sp <= f+80 \/ f+80+1 <= lo) ->
    shbase_ok psegsAUS m -> rng RNG lo (sp-lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rng RNG S 20 -> rng RNG (shadow_of S) 3 -> disjoint_from (tw q f) S 20 ->
    disjoint_from (tw q f) (shadow_of S) 3 -> disjoint_from (tw q f) A_SHGOT 8 -> disjoint_from (tw q f) A_SHVAR 8 ->
    evtF psegsAUS RNG (fun ms => exists m1,
      munch (tw q f) m m1 /\ wmono psegsAUS m m1 /\
      rw_cells psegsAUS m1 (q+10) [C1 (Z_to_bv 8 1)] /\ rw_cells psegsAUS m1 (q+24) [C1 (Z_to_bv 8 4)] /\
      rw_cells psegsAUS m1 (f+192) [C4 (wz 0)] /\
      gz_frame_presSAU [(S,S+20);(sp-16,sp)] m1 (ms_mem ms) /\
      A_serbytesF.dsl_ser_bytes_postA gp tp s0 s1 (wz q) (wz f) (wz S) s5 s6 (wz (f+192)) s8 s9 s10 s11
        F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x6a8))) sp S (f+80) 1 acc tr [Z_to_bv 8 71] lo m1 ms)
      (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz q) (wz f) (wz S) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (addr! (AddrAUS.f_dsl_serialize + 0x678))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros MI F0 F64 Q0 Q64 SEP F8 EQ P47 T E B C RF RQ S8 SH S47 SC ACL ZS PS ST LOI ROOM LOA SS SP BASE RST RI RS RZS DS DZS DG DV.
    eapply evtF_cut; [eapply ser_gz_tagSAU; eassumption|].
    intros ms (m1 & -> & MU & WM & MI1 & TAG & ERR & ONE & FOUR).
    assert (EP : shadow_of (f+80) = q+10).
    { rewrite EQ. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations; lia. }
    assert (NS : nshz (f+80) 1 = 1%nat).
    { unfold nshz. replace (f+80+1-1) with (f+80) by lia. rewrite Z.sub_diag. reflexivity. }
    assert (SHP : shz psegsAUS m1 (f+80) 1).
    { exists 1. split.
      - unfold shz_last_ok. right. split; [lia|]. Z.div_mod_to_equations; lia.
      - unfold shz_bytes. rewrite EP, NS. exact (rw_cells_bytes_at _ _ _ _ ONE). }
    eapply evtF_cut.
    { eapply (A_serbytesFW.dsl_ser_bytes_specA RNG sp S (f+80) 1 acc tr [Z_to_bv 8 71] lo m1);
        [exact S8|exact SH|exact S47|eapply rw_cells_transport; eassumption|exact ACL|
         eapply bytes_at_transport; eassumption|reflexivity|exact (rw_cells_bytes_at _ _ _ _ TAG)|exact PS|
         intros _; split; [lia|split; [lia|exact SHP]]|exact MI1|eapply A_serStrAW.stk_wmonoS; eassumption|
         exact ROOM|exact LOA|exact SS|exact SP|eapply gz_store_baseSAU; eassumption|exact RST|exact RI|exact RS|exact RZS|
         intros _; rewrite EP, NS; split;
           [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF|lia|lia]
           |eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RQ|lia|lia]]]. }
    intros ret POST. apply evtF_done. exists m1. split; [exact MU|]. split; [exact WM|].
    split; [exact ONE|]. split; [exact FOUR|]. split; [exact ERR|]. split; [|exact POST].
    destruct POST as (y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 &
                      y28 & y29 & y30 & y31 & m2 & -> & MUC & WMC & _).
    change (gz_frame_presSAU [(S,S+20);(sp-16,sp)] m1 m2).
    intros a cs H D. exact (rw_cells_transport _ _ _ _ _ _ H MUC WMC D).
  Qed.

  Lemma ser_gz_length_returnSAU : forall L st LB RNG S QS sp lo W s m (f q v fn : Z) (old10 : byte)
    (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32)
    (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    gz_scalar_preSAU AI L st LB RNG S QS sp lo W s m ->
    0 <= q -> q+36 < 2^64 -> rw_cells psegsAUS m (q+10) [C1 old10] -> rng RNG (q+10) 1 ->
    q = shadow_of f -> f mod 8 = 0 -> 88 <= fn -> In (ABase.mkABlock (ABase.ABFake 3) f fn) LB ->
    disjoint_from (lw q) A_SHGOT 8 -> disjoint_from (lw q) A_SHVAR 8 ->
    disjoint_from (lw q) StackA.A_UAR 4 -> disjoint_from (lw q) RtCellsA.A_UARGOT 8 ->
    disjoint_from (lw q) (shadow_of (sp-W)) (Z.of_nat (nshz (sp-W) W)) ->
    disjoint_from (lw q) QS 3 -> disjoint_from (lw q) S 20 ->
    (forall m1, munch (lw q) m m1 -> wmono psegsAUS m m1 -> rw_cells psegsAUS m1 (q+10) [C1 (Z_to_bv 8 (-8))] ->
       gz_scalar_contSAU AI L st LB RNG S QS sp lo W s m1 (bv_swrap 32 (v mod 2^64 + 0)) Q F fc
         (wz (addr! (AddrAUS.f_dsl_serialize + 0x6bc))) gp s0 s1 (wz q) s3 (wz S) s5 (wz v) s7 (wz (-8)) s9 s10 s11) ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz sp) gp (wz RTlsA.RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz q) s3 (wz S) s5 (wz v) s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz (addr! (AddrAUS.f_dsl_serialize + 0x6a8))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until t6. intros PRE Q0 Q64 OLD SLOT EQ F8 FN FB DG DV DU DUG DZ DZS DS K.
    destruct PRE as (S8 & SH & S47 & EQS & SP_S & SP32 & LOI & LOA & ROOM & WMIN & W32 & SP47 & ST & MI & BASE & UAR & UG & HA & LK & FKR & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS).
    eapply evtF_cut; [eapply ser_gz_lengthSAU; eassumption|].
    intros ms (m1 & -> & MU & WM & MI1 & POISON).
    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (AMalloc_iface.AI_frame AI L RNG st LB m m1 _ HA MU WM _).
      constructor; [|constructor]. cbn [fst snd]. right; right; right; right. exists 3, f, fn. split; [exact FB|].
      change (f <= 8 * (q+10-SHB) /\ 8 * (q+10-SHB) + 8 * (q+11-(q+10)) <= f+fn).
      rewrite EQ. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations; lia. }
    eapply (A_serU32AW.ser_u32A AI HSM0 FREL FFLAG Q RNG L st LB S QS (bv_swrap 32 (v mod 2^64 + 0)) sp lo W s m1);
      [exact S8|exact SH|exact S47|exact EQS|exact SP_S|exact SP32|exact LOI|exact LOA|exact ROOM|exact WMIN|exact W32|exact SP47|
       eapply A_serStrAW.stk_wmonoS; eassumption|exact MI1|eapply gz_store_baseSAU; eassumption|
       unfold StackA.uar_on in *; eapply rw_cells_transport; eassumption|eapply rw_cells_transport; eassumption|
       exact HA1|exact LK|exact FKR|exact TOP|
       unfold StackA.stk_shz0 in SZ |- *; eapply A_serU32AW.u32_shz0_munch; [exact SZ|exact MU|intros x Hx; exact (disjoint_outside _ _ _ x DZ Hx)]|
       exact FREE|eapply bytes_at_transport; eassumption|unfold A_serU32A.scellsA in SC |- *; eapply rw_cells_transport; eassumption|
       exact RST|exact RI|exact RFK|exact RS|exact RQS|].
    specialize (K m1 MU WM POISON). intros. eapply K; try eassumption.
    unfold gz_frame_presSAU. intros; eapply rw_cells_transport; eassumption.
  Qed.
End StoreJoins.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serStrA ShzArithA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeI6a RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
Section StringCalls.
  Context {rc : runConstT}.
  Local Open Scope Z_scope.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Local Lemma gz_string_strlen_frameSAU : forall L RNG st LB (m m' : word -> option byte)
      sp lo p (str slack : list byte),
    AddrAUS.img_hi <= lo -> lo + 32 + Callee6a.AM_STK <= sp -> sp <= 2^47 ->
    p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo ->
    A_serStrA.strlen_okA RNG m (sp-32) p str slack ->
    AHEAPa L RNG st LB m -> munch [(sp-32,sp)] m m' -> wmono psegsAUS m m' ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp-32) -> AHEAPa L RNG st LB m' ->
    A_serStrA.strlen_okA RNG m' (sp-32) p str slack.
  Proof.
    intros L RNG st LB m m' sp lo p str slack IMG ROOM SPH PL OK HA MU WM MI ST HA'.
    destruct OK as (RD & NN & SL & P0 & PH & SH & AW & RTC & RRS & _ & HL & _ & SZ & _ & SEP & RI & RS & RP & RW).
    assert (OUT : forall x, x < sp-32 -> outside [(sp-32,sp)] x)
      by (intros; cbn [outside]; split; [lia | exact I]).
    assert (D : forall a n, a+n <= sp-32 -> disjoint_from [(sp-32,sp)] a n)
      by (intros; cbn [disjoint_from]; split; [left; assumption | exact I]).
    assert (SD : forall a n, 0 <= a -> 0 < n -> a+n <= 2^47 ->
      disjoint_from [(sp-32,sp)] (shadow_of a) (Z.of_nat (nshz a n))).
    { intros a n A N E. apply D. rewrite ShzArithA.nshz_val by lia.
      rewrite ShzArithA.shadow_of_div. unfold HIGHMEM_LO, Callee6a.AM_STK in HL.
      unfold SHB. pose proof (ShzArithA.div8_bounds (a+n-1)). lia. }
    unfold A_serStrA.strlen_okA.
    split.
    { rewrite <- RD. apply RtCellsHeapA.rdn_ext_mrd.
      - rewrite unsigned_lit by lia. rewrite Nat2Z.inj_add, Nat2Z.inj_succ. lia.
      - intros x HX. rewrite unsigned_lit in HX by lia. rewrite Nat2Z.inj_add, Nat2Z.inj_succ in HX.
        assert (XB : bv_unsigned x < sp-32).
        { 
          unfold Callee6a.AM_STK in ROOM. lia. }
        unfold mrd. rewrite (MU x (OUT _ XB)). reflexivity. }
    split; [exact NN|]. split; [exact SL|]. split; [exact P0|]. split; [exact PH|].
    split; [eapply A_uwbodyFS.shz_munch; [exact P0|lia|exact SH|exact MU|apply SD; unfold Callee6a.AM_STK in ROOM; lia]|].
    split; [exact (A_uwbodyFS.asan_win_wmono m m' _ _ AW WM)|].
    split; [exact (RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m' HA HA' RTC)|].
    split.
    { destruct RRS as (R1 & R2 & R3). unfold CalleeI6a.rt_real_slots.
      assert (IDIS : forall a n, a+n <= AddrAUS.img_hi -> disjoint_from [(sp-32,sp)] a n)
        by (intros; apply D; unfold Callee6a.AM_STK in ROOM; lia).
      split; [eapply A_minvA.cell_munchA; [exact MU|apply IDIS; vm_compute; easy|vm_compute; easy|vm_compute; easy|exact R1]|].
      split; [eapply A_minvA.cell_munchA; [exact MU|apply IDIS; vm_compute; easy|vm_compute; easy|vm_compute; easy|exact R2]|].
      eapply rw_cells_transport; [exact R3|exact MU|exact WM|apply IDIS; vm_compute; easy]. }
    split; [exact MI|]. split; [exact HL|]. split; [lia|].
    split.
    { unfold StackA.stk_shz0 in SZ |- *. eapply A_serU32AW.u32_shz0_munch; [exact SZ|exact MU|].
      intros x Hx. eapply disjoint_outside; [apply SD | exact Hx];
        unfold HIGHMEM_LO, Callee6a.AM_STK in *; lia. }
    split; [eapply (ZdDeflRepA.mapped_of_stkA m' lo (sp-32)); [exact ST|lia|lia|exact IMG]|].
    exact (conj SEP (conj RI (conj RS (conj RP RW)))).
  Qed.

  Lemma ser_gz_string_returnSAU : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) st
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
      (S QS p sp lo W : Z) (s : list Z) (str slack : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= S ->
    S + 20 <= 2^47 ->
    QS = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB ->
    sp <= S ->
    sp mod 32 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    lo + W <= sp ->
    8352 <= W ->
    (sp - W) mod 32 = 0 ->
    sp <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
    AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m QS (repeat (Z_to_bv 8 0) 3) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m S s ->
    0 <= p < 2^64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 20 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG QS 3 ->
    (p <> 0 -> p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
               /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= p)
               /\ A_serKeptA.ser_inblkA LB p (Z.of_nat (length str) + 1)
               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m p (str ++ [Z_to_bv 8 0])) ->
    (p <> 0 -> A_serStrA.strlen_okA RNG m (sp-32) p str slack) ->
    (forall (m' : word -> option byte) (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.A_UAR)] ->
       AHEAPa L RNG st LB m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' sp W ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' QS (repeat (Z_to_bv 8 0) 3) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serU32A.scellsA m' S (s ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.ser_str (if p =? 0 then None else Some (map bv_unsigned str))) ->
       gz_frame_presSAU (A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) m m' ->
       (forall a cs, rw_cells psegsAUS m a cs ->
          (forall x, a <= x < a + Z.of_nat (cells_size cs) -> A_serKeptA.ser_keptA LB (A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) x) -> rw_cells psegsAUS m' a cs) ->
       (forall a bs, bytes_at psegsAUS m a bs ->
          (forall i, (i < length bs)%nat -> A_serKeptA.ser_keptA LB (A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) (a+Z.of_nat i)) -> bytes_at psegsAUS m' a bs) ->
       (forall a n, shz0 psegsAUS m a n -> disjoint_from (A_vnvA.vnv_entW L lo sp ++ [(S, S + 20)]) (shadow_of a) (Z.of_nat (nshz a n)) -> shz0 psegsAUS m' a n) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR z1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) z5 z6 z7 x8 x9 z10 z11 z12 z13 z14 z15 z16 z17
                                 x18 x19 (wz S) x21 (wz p) x23 x24 x25 x26 x27 z28 z29 z30 z31)
                            F (wz (addr! (AddrAUS.f_dsl_serialize + 0x73c))) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz S) x21 (wz p) x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (addr! (AddrAUS.f_dsl_serialize + 0x730))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S8 SH S47 EQS SPS SP32 LOI LOA LOW W0 W32 SPH ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ SMF SZS SC P64 RSTK RIMG RFK RS RQS STRL SOK K.
    eapply evtF_cut; [apply ser_gz_string_callSAU|]. intros ms ->.
    apply (@A_serStrAW.ser_strA rc A_serKeptA.ser_keptA (fun LB W x => iff_refl (A_serKeptA.ser_keptA LB W x)) A_serKeptA.ser_inblkA (@A_serbytesFW.dsl_ser_bytes_specA rc) A_serKeptA.ser_kept_bytes A_serKeptA.ser_inblk_subA (@A_serKeptA.ser_inblk_shzA rc) (@A_serKeptA.ser_inblk_keptA rc) AI HSM0 FREL FFLAG
      Q RNG L st LB S QS p sp lo W s str slack m F fc (wz (addr! (AddrAUS.f_dsl_serialize + 0x73c))) x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 (wz S) x21 (wz p) x23 x24 x25 x26 x27 x28 x29 x30 x31).
    - exact S8.
    - exact SH.
    - exact S47.
    - exact EQS.
    - exact SPS.
    - exact SP32.
    - exact LOI.
    - exact LOA.
    - exact LOW.
    - exact W0.
    - exact W32.
    - exact SPH.
    - exact ST.
    - exact MI.
    - exact SHB0.
    - exact UAR0.
    - exact UGOT.
    - exact HA.
    - exact LK.
    - exact FKR.
    - exact HTOP.
    - exact SZ.
    - exact SMF.
    - exact SZS.
    - exact SC.
    - exact P64.
    - exact RSTK.
    - exact RIMG.
    - exact RFK.
    - exact RS.
    - exact RQS.
    - exact STRL.
    - intros PN mf MU WM MI' ST' HA'. exists slack.
      destruct (STRL PN) as (PL & _).
      eapply (gz_string_strlen_frameSAU L RNG st LB m mf sp lo p str slack);
        [exact LOI|unfold Callee6a.AM_STK; lia|exact SPH|exact PL|exact (SOK PN)|exact HA|
         exact MU|exact WM|exact MI'|exact ST'|exact HA'].
    - intros. rewrite (ret_pc_even (addr! (AddrAUS.f_dsl_serialize + 0x73c))) by (vm_compute; easy).
      eapply K; try eassumption.
      + unfold gz_frame_presSAU. intros. eapply rw_cells_transport; eassumption.
      + intros. eapply A_serKeptA.ser_kept_cells; eassumption.
      + intros. eapply A_serKeptA.ser_kept_bytes; eassumption.
      + intros. eapply A_serU32AW.u32_shz0_munch; [eassumption|eassumption|]. intros. eapply disjoint_outside; eassumption.
  Qed.
End StringCalls.
