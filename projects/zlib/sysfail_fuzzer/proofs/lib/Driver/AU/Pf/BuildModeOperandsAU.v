(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Arr Cells Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeBuilderAU BuildModeReadAU BuildModeReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BuildModeCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require BuildModeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU build_mode_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Builder := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeBuilderAU.
Module Return := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeReturnAU.
Module Store := Builder.Store.
Module Count := Builder.Count.
Module Read := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BuildModeReadAU.
Module Input := BuildModeModel.Input.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
Section Operands.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (ctx:actxA) (a mode rw lo sp:Z)
    (v:vmc) (payload:list byte) (m0:word->option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word.
  #[local] Abbreviation state := (Store.state a mode lo sp v payload m0).
  #[local] Abbreviation ev m off r := (evtF segs R Q (MS r F (wz (AddrAUS.f_build_mode+off)) fc None m (seg_rom segs))).
  #[local] Abbreviation encode := (map (Z_to_bv 8)).
  #[local] Abbreviation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  Definition entry := mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz a) (wz mode) (wz rw) x13 x14 x15 x16 x17 x18 x19
    x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
  #[local] Abbreviation terminal := (Count.terminal R Q mode rw sp F fc x3 x4).

  Hypotheses (L:Store.layout a mode lo sp v payload) (image:image_range)
    (vr:rng R a VSIZE) (vs:rng R (shadow_of a) (Z.of_nat (nshz a VSIZE)))
    (pr:rng R (mv_prog v) (mv_prog_len v)) (ps:rng R (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))).
  Hypotheses (bottom:ATOP<=lo) (stack_rng:rng R lo (sp-lo)).
  Hypotheses (ctx_ok:fpA ctx R) (globals:glob_shzSAU m0)
    (buffer_rng:rng R mode 16) (shadow_rng:rng R (shadow_of mode) 1)
    (zero:bytes_at segs m0 (shadow_of mode) [Z_to_bv 8 0]).

  Hypothesis base:shbase_ok segs m0.

  Lemma run bytes :
    state (mv_pc v) bytes m0 ->
    (forall body final trailing mx,
        build_mode_siteSU.build_mode_funU (mv_frame_end v) payload (mv_pc v)=(body,ZArmsD.gz_rw body,final) ->
        state final (encode body++trailing) mx -> terminal mx (Z.of_nat (length body))) ->
    ev m0 0x38 entry.
  Proof.
    intros active K. unfold entry.
    eapply BuildModeCallsAU.entry;[exact base|exact image|].
    eapply (Read.take R Q a mode lo sp v payload m0 F fc (wz (addr! (AddrAUS.f_build_mode+0x54)))
      x3 x4 x5 x6 x7 (wz rw) (wz mode) (wz A_SHVAR) (wz rw) x13 x14 x15 x16 x17 (wz a) (wz SHB)
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (mv_pc v) bytes m0);try eassumption.
    intros b q1 m1 r1 u1 u2 u3 u4 u5 first S1.
    pose proof (Store.cursor _ _ _ _ _ _ _ _ _ _ active) as bound.
    pose proof (Input.obyte_range (mv_frame_end v) payload (mv_pc v) (proj2 bound)) as br.
    rewrite first in br. rewrite ret_pc_even by (lia || reflexivity).
    apply (BuildModeCallsAU.second R Q F fc r1 (wz sp) x3 x4 x5 x6 x7 u1 u2 u3 u4 u5 x16 x17
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 a mode rw m1 b
      (proj1 br) (Store.memory _ _ _ _ _ _ _ _ _ _ S1) image).
    intros p t.
    eapply (Read.take R Q a mode lo sp v payload m0 F fc (wz (addr! (AddrAUS.f_build_mode+0x78)))
      x3 x4 x5 x6 x7 (wz rw) (wz mode) p t u3 u4 u5 x16 x17 (wz a) (wz SHB)
      (wz (b mod 5)) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 q1 bytes m1);try eassumption.
    intros nx q2 m2 r2 t1 t2 t3 t4 t5 second S2.
    pose proof (Store.cursor _ _ _ _ _ _ _ _ _ _ S1) as b1.
    pose proof (Input.obyte_range (mv_frame_end v) payload q1 (proj2 b1)) as nr. rewrite second in nr.
    rewrite ret_pc_even by (lia || reflexivity).
    eapply (Builder.run R Q ctx a mode rw lo sp v payload m0 F fc r2 x3 x4 x5 x6 x7 t1 t2 t3 t4 t5 x16 x17
      x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 L image vr vs pr ps base bottom stack_rng ctx_ok globals buffer_rng shadow_rng zero
      m2 q2 bytes (b mod 5) nx);[apply Z.mod_pos_bound;lia|exact (proj1 nr)|exact S2|].
    intros ex final trailing mx loop S. apply K with (trailing:=trailing) (final:=final);[|exact S].
    exact (build_mode_siteSU_proof.bm_model _ _ _ _ _ _ _ _ _ first second loop).
  Qed.
  #[local] Abbreviation returned := (Return.returned R Q sp F fc x3 x4 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  Lemma complete bytes prev k junk :
    state (mv_pc v) bytes m0 -> Store.scalar_layout a mode lo sp rw ->
    rw_cells segs m0 rw [C4 prev] -> bytes_at segs m0 (shadow_of rw) [Z_to_bv 8 k] ->
    (k=0 \/ (1<=k<=7 /\ rw mod 8+3<k)) -> rng R rw 4 -> rng R (shadow_of rw) 1 ->
    sp+112<=2^47 -> rng R sp 112 -> disjoint_from (Store.all_writes a mode sp rw) sp 112 ->
    rw_cells segs m0 sp (Return.Frame.saved junk [x27;x26;x25;x24;x23;x22;x21;x20;x19;x18;x9;x8;x1]) ->
    (forall body final rest m',
       build_mode_siteSU.build_mode_funU (mv_frame_end v) payload (mv_pc v)=(body,ZArmsD.gz_rw body,final) ->
       Z.of_nat (length (encode body++Z_to_bv 8 0::rest))=16 ->
       Store.output a mode lo sp v m0 rw final (encode body++Z_to_bv 8 0::rest) (wz (ZArmsD.gz_rw body)) m' ->
       stk segs m' lo (sp+112) -> returned m') ->
    ev m0 0x38 entry.
  Proof.
    intros active scalar old rwsh valid field shadow top frame_rng sep saved K.
    apply (run bytes active). intros body final trailing mx model S.
    pose proof (Store.cursor _ _ _ _ _ _ _ _ _ _ active) as bound.
    pose proof (SU_A35_proof.bm_fun35 (mv_frame_end v) payload (mv_pc v) (proj2 bound)) as shape.
    rewrite model in shape;cbn [fst snd] in shape. destruct shape as (range & len & chars).
    destruct trailing as [|b tail].
    { pose proof (Store.capacity _ _ _ _ _ _ _ _ _ _ S) as cap. rewrite app_nil_r,length_map in cap;lia. }
    unfold Count.terminal. intros u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u18 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31.
    eapply (Return.done R Q a mode rw lo sp v payload m0 F fc u1 x3 x4 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17
      u18 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      mx final (Z.of_nat (length body)) body b tail prev k junk);
      try eassumption;try reflexivity;try lia.
    intros m' out full.
    pose proof (Store.capacity _ _ _ _ _ _ _ _ _ _ S) as cap.
    eapply (K body final tail m' model);[rewrite length_app in cap |- *;exact cap|exact out|exact full].
  Qed.
End Operands.
