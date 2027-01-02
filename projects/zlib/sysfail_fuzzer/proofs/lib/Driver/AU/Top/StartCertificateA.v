(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase A_j2pFldC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGenSA MokRoomSA MokLogicSA MokRulesSA MokPrimSA MokInvSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require MokSA MokStartSA MokInvStartSA MokStartFactsSA AsanTopDefsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require QuantitativeStart StartAU WalkRules.
Import ListNotations.
Local Open Scope Z_scope.
Section Certificate.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo.
  Hypothesis AT : ATOP = bv_unsigned (en_sp en) - stack_max_size.
  Hypothesis inp_ok : valid_input_either inp.
  Hypothesis lim : target_alloc_limit <= vm_limit (m_vmmaps mo).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation inv := (MokLogicSA.INV nm (MokInvStartSA.B6s V) MokInvStartSA.L6s
    (MokInvStartSA.B8s V) MokInvStartSA.NL0s MokStartSA.A0_PAGES (MokInvStartSA.N0s mo)
    (MokInvStartSA.Y0s mo) ks MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A)).
  Local Opaque MokRoomSA.NMAX_A.

  Lemma initial : inv [] (AsanTopDefsSA.s0SA (AsanTopDefsSA.L_startSA en V)) (AsanTopDefsSA.demat mo)
    (MokStartSA.RNG0s en V mo) (MokStartSA.A0s en V) 0.
  Proof.
    destruct (MokStartFactsSA.start_factsA en inp w V m mo J) as (N & P & L & NN & LA).
    eapply MokInvStartSA.inv_start; try exact J; try exact AT; try exact N; try exact P; try exact L; try exact NN; try exact LA.
    - apply (QuantitativeStart.allocator_owner (StartAU.ranges V) J3CapSitesSA.PRIM_CAP_A RunDSA.ALLOC_CAP_A J3CapSitesSA.CNT_CAP_A).
      + apply (StartAU.owned en inp); [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_V _ _ _ _ _ _ J)|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pFldC.j_pfc _ _ _ _ _ _ J)|
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J)|exact AT|exact inp_ok].
      + exact lim.
    - exact WalkRules.height_nonnegative.
    - apply Z.leb_le; reflexivity.
    - change (MokStartSA.A0_PAGES <= Z.of_nat MokPrimSA.NMAX_SA).
      rewrite MokPrimSA.NMAX_SA_Z. apply Z.leb_le; vm_compute; reflexivity.
    - eapply Z.le_trans; [|exact lim]. change (MainFactsAsan.asan_eager + Z.of_nat MokPrimSA.NMAX_SA * 4096 <= target_alloc_limit).
      rewrite MokPrimSA.NMAX_SA_Z. apply Z.leb_le; vm_compute; reflexivity.
  Qed.
  Lemma room : MokInvSA.ROOM_MAX nm MokInvStartSA.NL0s MokStartSA.A0_PAGES (MokInvStartSA.N0s mo)
    (MokInvStartSA.Y0s mo) MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A MokRoomSA.SEC_MAX_A ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Proof.
    destruct (MokInvStartSA.start_n0y0 en inp w V m mo J) as [N Y].
    apply MokRoomSA.room_max_A; first [assumption|split; apply Z.leb_le; vm_compute; reflexivity].
  Qed.
End Certificate.
