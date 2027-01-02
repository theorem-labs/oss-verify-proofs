From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pRt () := KReplay.lz_vm "##>qC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU8A_j2pImg;j_img_cells!s}a4DUAU6DAUImg8PAEF_EXTK47Corelib4Init9Datatypes4list02I9!tAZ3Lib5Cells4cell00K!spk5!u&<3nat02!sEA1C!sE+5Lists7ListDef6repeatI45stdpp9bitvector;definitions2bv00!t/,7Numbers7BinNums1N!tM/!sD38positive!sKI3C!tY@7Z_to_bv!t\>Z01!xNB!sF35Logic2eq01I!s`<bool!u|/!sF8!sf3!t$,0C46Std!wG+4List7existsbI!{I`2AS:MainExport5mfact00!}Dom!}C$oversC5!u=&6ZArith6BinInt1Z3add!sC<6of_natC!v\;6lengthC!|<e;cells_bytes!uye=MainFactsAsan>!sO$mem_facts!t|`7InitMem:rw!t{%_bC<!#5?c3Tr25AsanW4AImg5asegs!{T83and01!w7f7cell_wf!sqf8!x&%wf!|:7=!#4X$_!y@%!uJ84True!}z>3nat00!twf:!tw%size!t;<:comparison!#3==!sL/2!sLH3C!uq76eq_ind!#4,75False00I!vR=0!s{89!s_$_in!~7=2le!~p=pow!#7N?2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JRT.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).
  Ltac ja := jauto en inp w V m mo J.

  Lemma j_cell : forall a n v, rbytes_ok a (Z_to_le_bytes n v) = true -> length (Z_to_le_bytes n v) = n ->
    0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> MemRel.cell asegs m a n v.
  Proof using J.
    intros a n v HB HL H0 H1. unfold MemRel.cell.
    pose proof (j_rbytes en inp w V m mo J a (Z_to_le_bytes n v) HB H0 ltac:(rewrite HL; lia)) as B.
    pose proof (bytes_at_rdn asegs m a _ 0 n B ltac:(lia)) as R.
    change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. cbn [skipn] in R.
    assert (E : firstn n (Z_to_le_bytes n v) = Z_to_le_bytes n v) by (rewrite <- HL at 1; apply firstn_all).
    rewrite E in R. exact R.
  Qed.
  Ltac jcl := apply j_cell; [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; intro; discriminate
                            | vm_compute; intro; discriminate].

  Lemma j_rt_cells : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Proof using J.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, shbase_ok, uar_on,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA.
    jconj; first [ja | jcl].
  Qed.

  (**    's zero extension from the image in one cover check and one image-bytes check (the fact scan per byte is skipped) *)
  Lemma j_aef_ext : rw_cells psegs m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].
  Proof using J.
    ltac2:(KReplay.run1z (kr_t_A_j2pRt ()) [] "#%g=p%1p'2g0000p,2enp,3inpp,1wp,1Vp,1mp,2mop,1Jg001GS10g002Zg003:S11g004Dg005NS12Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg005mO1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S13g006Lg006kg007Ng007lS14Q!s%$g008QS15!sT'6O1S17O1S18g0096Q17g009\S19O2S1:Q13O3O2S1;g00::S1<Q11O1O3S1=g00:ZS1>g00;4S1?g00;TS1@O2S1Ag00<4S1BQ!s>$<Ng00<jg00>>Q10g00?U!s-%@2g00@RQ!tN$A2Q1=O1S1CO2S1DO1O2S1EO2g00BAO3Q1@O3dQ1AQ!s~'C`g00E0Q10Q1C!sG'g00FHg00FcQ1;O1g00GnQ!u/'1g00I:Q18Q!uS&g00I\S1FO4Q!uA$J8S1GQ13O2!t4$Gg00JW!te$Q1D!tM$Bg00KeS1Hg00LKS1Ig00M1S1J!ss$MWQ1HQ1I!s+$Hp-0f0g00N3S1Kg00NPQ1Ki201cn0112000030!s#$i211epB0121Q1FQ1Jf0O6Q!s[%lQ1Kf0O2i221HpB2122i231x!sU$3S1Lg00OKS1MQ19Q10O2dQ1LQ1MQ1Eg00Ogg00PDS1N!xr$!xj$Q!s3&!s%%6!yW+2O2dO?o").
Qed.

  Lemma j_amp_aefI : A_mainStmt.aef_cellsIA m.
  Proof using J. unfold A_mainStmt.aef_cellsIA. jconj; [ja | ja | exact j_aef_ext]. Qed.

  Lemma j_amp_egot : rw_cells psegs m AddrAU.a_main_1 [C8 (Z_to_bv 64 AddrAU.d_stderr)]
                     /\ rw_cells psegs m AddrAU.d_stderr [C8 (Z_to_bv 64 RSTDERR)].
  Proof using J. split; ja. Qed.

  Lemma j_amp_ssp : exists canary, rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
                                     [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard)]
                                   /\ rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard [C8 canary].
  Proof using J.
    exists (Z_to_bv 64 (V 45%nat)). split; [ja|]. exact (j_guard en inp w V m mo J).
  Qed.
End JRT.
