(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsFrameAU GzipParamsGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Local Open Scope Z_scope.
Module Frame := GzipParamsFrameAU.
Module Guard := GzipParamsGuardAU.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation segs := psegsAUS.

Section Entry.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state -> Prop) (sp lo p:Z) (m:word -> option byte) (F:bvmap 5 word) (fc:bv 32).
  Variables ra gp tp t0 t1 t2 s0 s1 lv sv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Local Notation ev M pc regs := (evtF segs R Q (MS regs F pc fc None M (seg_rom segs))).
  Local Notation pc n := (wz (addr! (AddrAUS.f_gzsetparams+n))).
  Local Notation initial := (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) lv sv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  Local Notation edits := [(sp-80,sp)].
  Local Notation frame mx bytes := (rw_cells segs mx (sp-80) (Frame.saved bytes [s7;s6;s5;s4;s3;s2;s1;s0;ra])).
  Local Notation image_range := (rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo)).
  Local Notation invalid g := (gz_mode g<>GZ_WRITE \/ (gz_err g<>0 /\ gz_again g=0) \/ gz_direct g<>0).

  Theorem run gd gi blocks g :
    GzStateAU.gzrepA gd gi m blocks p g -> gz_fpA R p -> 0<p -> p+248<=lo ->
    HIGHMEM_LO<=lo -> lo+80<=sp -> sp<=2^47 -> sp mod 16=0 -> stk segs m lo sp ->
    mem_inv segs m -> shbase_ok segs m -> image_range -> rng R (sp-80) 80 ->
    (invalid g -> forall mx u v, munch edits m mx -> wmono segs m mx -> mem_inv segs mx -> stk segs mx lo sp ->
      ev mx (ret_pc ra) (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-2)) lv sv u v a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)) ->
    (gz_mode g=GZ_WRITE -> (gz_err g=0 \/ gz_again g<>0) -> gz_direct g=0 -> forall mx bytes,
      munch edits m mx -> wmono segs m mx -> mem_inv segs mx -> stk segs mx lo (sp-80) -> frame mx bytes ->
      ev mx (wz AddrAUS.f_gz_error)
         (mkR (pc (0xd0+8)) (wz (sp-80)) gp tp t0 t1 t2 (wz (p+120)) sv (wz p) (wz 0) (wz 0)
           (wz 0) (wz 0) a5 a6 a7 lv s3 (wz p) (wz SHB) (wz (shadow_of (p+120))) s7 s8 s9 s10 s11 t3 t4 t5 t6)) ->
    ev m (wz AddrAUS.f_gzsetparams) initial.
  Proof.
    intros rep fp pos interval high room ceil align stack inv base img frame_rng reject proceed.
    eapply Frame.enter with (lo:=lo);try eassumption. intros mx bytes changed mono inv1 stack1 saved.
    assert (shape:gz_blkA m p) by (destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & facts);tauto).
    assert (apart:disjoint_from edits p 248) by (cbn [disjoint_from fst snd];split;[left;lia|exact I]).
    assert (shadow:forall x,SHB<=x<HIGHMEM_LO -> outside edits x) by (intros;cbn [outside fst snd];split;[lia|exact I]).
    pose proof (Guard.handle_fields_after edits R m mx gd gi blocks p g rep fp changed mono apart shadow)
      as (mode & err & again & direct & level & strategy).
    assert (keep:shbase_ok segs mx).
    { destruct base as (got & location). split; eapply rw_cells_transport;first [eassumption|idtac].
      - cbn [disjoint_from fst snd cells_size csize]. split;[left|exact I].
        assert (A_SHGOT+8<=HIGHMEM_LO) by (vm_compute;discriminate || reflexivity). lia.
      - cbn [disjoint_from fst snd cells_size csize]. split;[left|exact I].
        assert (A_SHVAR+8<=HIGHMEM_LO) by (vm_compute;discriminate || reflexivity). lia. }
    eapply (Guard.run R Q mx) with (mode:=gz_mode g)(err:=gz_err g)(again:=gz_again g)(direct:=gz_direct g);
      first [exact (proj1 shape)|eassumption|lia|idtac].
    - intros invalid r0 r6 u v. eapply Frame.leave with (lo:=lo);try eassumption.
      intro full. exact (reject invalid mx u v changed mono inv1 full).
    - intros write valid closed. exact (proceed write valid closed mx bytes changed mono inv1 stack1 saved).
  Qed.
End Entry.
