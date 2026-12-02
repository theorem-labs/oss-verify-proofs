(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Frame Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MessageStringAU GzErrorMsgRouteKit2SAU
  GzErrorStrlenKitSAU GzErrorMsgPre2SAU GzErrorCaseDPathSAU GzPutsPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A57_proof.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Section Scan.
  Context {rc:runConstT}.
  Lemma ready L RNG ast blocks m lo q depth a str :
    AMalloc_iface.AHEAP AI L RNG ast blocks m -> RtCellsA.rt_cellsA m ->
    mem_inv psegsAUS m -> stk psegsAUS m lo q -> stk_shz0 psegsAUS m q depth ->
    ATOP+4096<=lo -> lo<=q-depth -> 4096<=depth -> q<=2^47 ->
    ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> ExecF.rng RNG lo (q-lo) ->
    MessageStringAU.string_data RNG m a str ->
    exists slack, A_strlenA.strlen_okA RNG m q a (map (Z_to_bv 8) str) slack.
  Proof.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK with 4096.
    intros HEAP RTC MI ST SZ AT DEP ROOM TOP IMG STACK
      (A0 & BYTE & slack & DATA & PAD & END & SH & WIN & RX & SR).
    pose proof (@ATOP_lo rc) as FLOOR. pose proof (@ATOP_hi rc) as CEIL.
    exists slack. apply GzErrorMsgRouteKit2SAU.gemr_strlen_okA;
      rewrite ?length_map; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK with 4096; unfold zlength in *.
    - replace (map (Z_to_bv 8) str ++ Z_to_bv 8 0 :: slack) with
        ((map (Z_to_bv 8) str++[Z_to_bv 8 0])++slack) in DATA by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app in DATA as [BS _]. exact BS.
    - apply SU_A57_proof.nonul57. exact BYTE.
    - change (map (Z_to_bv 8) str ++ Z_to_bv 8 0 :: slack) with (map (Z_to_bv 8) str ++ [Z_to_bv 8 0] ++ slack) in DATA.
      rewrite app_assoc in DATA. apply bytes_at_app in DATA as [_ D].
      rewrite length_app,length_map,Nat2Z.inj_add in D. cbn [length Z.of_nat] in D. replace (a+Z.of_nat (length str)+1) with (a+(Z.of_nat (length str)+Z.of_nat 1)) by lia. exact D.
    - replace (a+Z.of_nat (length str)+1) with (a+(Z.of_nat (length str)+1)) by lia. exact PAD.
    - lia.
    - unfold ATOP_MIN in *. lia.
    - exact SH.
    - exact WIN.
    - exact RTC.
    - eapply GlobRelroHeapA.rtsl_heapA;exact HEAP.
    - exact MI.
    - unfold HIGHMEM_LO,ATOP_MIN in *. lia.
    - exact TOP.
    - unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAUS m (q-depth) depth);[| | | | |exact SZ];lia.
    - eapply A_zallocA.stk_mapped;[exact ST| | | ];unfold ATOP_MIN in *;lia.
    - left. lia.
    - exact IMG.
    - eapply ExecF.rng_sub;[exact STACK|lia|lia].
    - exact RX.
    - exact SR.
  Qed.

  Lemma scan_to_write RNG Q sp lo depth m a str slack F fc
    (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) :
    let q := sp-48 in let n := zlength str in
    n < 2^31 -> 4096<=depth -> HIGHMEM_LO<=lo -> lo<=q-depth -> q<=2^47 ->
    stk psegsAUS m lo q -> stk_shz0 psegsAUS m q depth ->
    ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    A_strlenA.strlen_okA RNG m q a (map (Z_to_bv 8) str) slack ->
    (forall u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m',
      GzCallAU.gz_stk_chgA psegsAUS lo q m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo q ->
      ExecF.evtF psegsAUS RNG Q
        (GzPutsPfAU.gzsu_any (wz GzPutsPfAU.GZSU_204) sp gp tp u0 u1 u2 s0 (wz n) s0 (wz a) (wz n)
          b3 b4 b5 b6 b7 (wz a) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F AddrAUS.f_gz_write fc m')) ->
    ExecF.evtF psegsAUS RNG Q
      (GzPutsPfAU.gzsu_any ra sp gp tp t0 t1 t2 s0 (wz a) a0 a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GzPutsPfAU.GZSU_164 fc m).
  Proof.
    intros q n N ROOM HL FLOOR TOP ST SZ IMG SC K.
    apply GzPutsPfAU.gzsu_p164AU;[exact IMG|].
    unfold GzPutsPfAU.gzsu_any. fold q.
    assert (U : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold HIGHMEM_LO in *;lia).
    eapply GzErrorStrlenKitSAU.gea_strlen_callA with (str:=map (Z_to_bv 8) str) (slack:=slack);
      [rewrite U;exact SC|reflexivity|].
    intros u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' KEEP. rewrite U in KEEP.
    pose proof (GzErrorMsgPre2SAU.gea_strlen_chgA m m' lo q depth KEEP SZ ROOM ltac:(change (lo<=q-4096);lia) ltac:(lia) TOP) as CH.
    destruct KEEP as (_ & _ & DEF & MI).
    assert (ST' : stk psegsAUS m' lo q) by (eapply GzErrorCaseDPathSAU.gecdo_stk_definedA;[exact ST|exact (proj1 CH)|exact DEF|unfold HIGHMEM_LO in *;lia]).
    rewrite length_map. replace (ret_pc (wz GzPutsPfAU.GZSU_176)) with (wz GzPutsPfAU.GZSU_176) by (apply bv_eq;reflexivity).
    eapply (GzPutsPfAU.gzsu_p176AU RNG Q n sp);[exact IMG|unfold n,zlength in *;lia|lia|].
    intros _. apply K;assumption.
  Qed.
End Scan.
