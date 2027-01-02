(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzRepsCA GzCallInstSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadHeadA GzipAvailFrameA GzipReadFileLoopEntryA GzipReadFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Head:=GzipBulkReadHeadA. Module F:=GzipAvailFrameA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Theorem clear {rc:runConstT} resv D T L R m st d lb lib fk lo B p g base n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk Q :
  4368<=D -> 0<n<=32768 -> gz_skip g=0 -> bv_unsigned a0=p ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  (base+n<=lo \/ bv_unsigned sp<=base) -> rw_cells img m base [CB (Z.to_nat n) junk] ->
  (forall mid ms, Head.at_head R mid lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
    F.pre resv D T L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> hand mid d lib p g -> rw_cells img mid base [CB (Z.to_nat n) junk] ->
    F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf base n a) lo m st d mid lib fc B R ->
    evtF img R Q ms) ->
  evtF img R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros depth width skip file pre runtime held away dst next.
  eapply (GzipReadFileLoopEntryA.start_at resv D T);[lia|exact width|exact skip|exact file|exact pre|exact runtime|exact held|exact away|exact dst|].
  intros r0 r1 r2 r3 r4 r5 j0 j8 j56 mid parent pinned held1 stack dst1 first.
  eapply next;[|exact parent|exact pinned|exact held1|exact dst1|exact first].
  exists j0,j8,j56,s2,(wz (shadow_of p+14)),s9,ra,t0,t1,t2,r0,r1,r2,r3,r4,r5,a6,a7,t3,t4,t5,t6,fr.
  exact (conj eq_refl stack).
Qed.
