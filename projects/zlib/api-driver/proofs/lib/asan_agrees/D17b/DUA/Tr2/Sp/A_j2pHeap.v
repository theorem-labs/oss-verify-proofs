                                                                                                                                            
                                              
                                                                                                                    
                                                                                                                    
                                                                                                                    
                                                                                                                   
                                               
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ALayout ARep ARepQ ASec ADepot AFake_iface AHeapP AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pImg A_j2pRep1 A_j2pRep2 A_j2pRep3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pRep4 A_j2pRep5 A_j2pRep6 A_j2pLay A_j2pSh0 A_j2pSec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pDep A_j2pFake.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pHeap () := KReplay.lz_vm "##<aI<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW5ABase7alayout00I47Corelib4Init9Datatypes4lis!sF@prod!sF/7Numbers7BinNums1Z00C46Stdlib5Lists4List4inclC!uCb2Sp9A_j2pHeap7RESV_of!t<72InK!u9A1!uY25Logic3and00C5!sx&6ZArith6BinInt1Z2le!sB>tK!sy72ex01C!t[;3fst!sC=sndK!tu<1C!y1h=AMalloc_iface4pcovK!xL?2!sD=8positive!sKI3C!{BoAIMG_HI!tGG1!x3<3mul!tdo4al_V!zH<3nat!vI/!sE7!tz>add!tzo<al_ptr_array!u{st!swo6al_ctx!syo8al_nodes!s{sstore!{Opal_fake!#3s8or!#5092eq00!}#uLO!#6f<lis!{E?!sF%1!#639q!s@;or02!#5Pv8aresv_ok".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.

                                                                                                               
                    
Definition A_J2P_U : list (list Z) :=
  ArmStmtA.ATRACES_A
  ++ map (fun r => [AMALLOC_PC; r]) A_mainStmt.A_MN_MALLOC_RAS
  ++ map (fun r => [AFREE_PC; r]) A_mainStmt.A_MN_FREE_RAS
  ++ map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA]) SpineStmtA.A_TR_MALLOC_RAS
  ++ map (fun r => [AMALLOC_PC; r]) SpineStmtA.A_TR_MALLOC_RAS
  ++ [[AFREE_PC; SpineStmtA.A_TR_FREE_RA; A_mainStmt.A_MN_TR_RA]; [AFREE_PC; SpineStmtA.A_TR_FREE_RA];
      [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA]; [AMALLOC_PC]; [AFREE_PC]].

Lemma A_J2P_U_len : (length A_J2P_U <= 4096)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_bud : 3 + ADepot.BUD A_J2P_U (fun _ => 0) 0 < 1048576.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma A_J2P_U_cnt : 1 + ADepot.CNT A_J2P_U (fun _ => 0) 0 < 65536.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

                                             
Definition RESV_of (L : ABase.alayout) : list (Z * Z) :=
  [(ABase.AIMG_LO, ABase.AIMG_HI); (0x7fff7000, 0x10007fff8000);
   (4096 * ABase.al_V L 221%nat, 4096 * ABase.al_V L 221%nat + 137439023104);
   (ABase.al_ptr_array L, ABase.al_ptr_array L + 0x800000);
   (ABase.al_t L, ABase.al_t L + 4096); (ABase.al_ctx L, ABase.al_ctx L + 65536);
   (ABase.al_nodes L, ABase.al_nodes L + 1048576); (ABase.al_store L, ABase.al_store L + 8388608);
   (ABase.al_fake L, ABase.al_fake L + 11571200); (4096 * ABase.al_V L 323%nat, 4096 * ABase.al_V L 323%nat + 4096);
   (4096 * ABase.al_V L 91%nat, 4096 * ABase.al_V L 91%nat + 0x10000);
   (4096 * ABase.al_V L 220%nat, 4096 * ABase.al_V L 220%nat + 0x38e000);
   (4096 * ABase.al_V L 258%nat, 4096 * ABase.al_V L 258%nat + 4096);
   (4096 * ABase.al_V L 503%nat, 4096 * ABase.al_V L 503%nat + 4096);
   (4096 * ABase.al_V L 584%nat, 4096 * ABase.al_V L 584%nat + 4096)].

Lemma aresv_of : forall L RESV, incl (RESV_of L) RESV -> AMalloc_iface.aresv_ok L RESV.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_j2pHeap ()) [] "#$CKp%1p%2p'2g0000g001Fg001fg002FS10Q10O2S11O1g002dQ11g003=S12f1O1f0O3Q!sK$g004RS13!sG%4iS14!s?%f1f0O4Q12f4O1O3S15!sT%5IS16g005dS17f3f0O2g006@S18f0f2O2!s6%\Q11!s%$6Q!t'$f0f7O3!s5$7g0076S19!t7&0O3f2O2Q18f2g007SS1:!sA,O!sy$i202ivpB0120Q!tq+4f3O4S1;g0080S1<!t9%Q1;f6!t:'Q!t5'Q1;O3f1!t6%1Q!t1'!s=$O2O2f5Q1;f2O2f0O4O4i212Hx!t?$1i221!s1%2g008KS1=f4f2f!v5$>ei233Hin!sG$3i242hi!s2$4i252lo!s2$5!t<'5Q1>pB1000pB1124!s+$5Q1<Q1=!uu$9dS1?g00:BS1@Q!s%Og00:gS1AO1!s$9S1BO1S1C!s4'DO1S1Eg00;LS1F!vO&=f2Q1?!t=J<`S1GQ!s%&@Q!s2,!s%D!ts$S1H!tz;!s$ES1I!twJ!s%-G!s%RC!tVE!s$AS1JO3S1K!vz'g00=ES1L!u1$!wU$Mg00=bS1Nf3g00?3S1OQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%9g00?R!{VE!s$~!s$\S1P!sKE!s$~!s$~!s$MS1QO1S1RO2O2S1Sg00@1S1TQ1S!#6DKG!s2:@Q1D!t5,UO1!s$F2S1VO3S1W!#5o,@NS1Xf3O1Q1TQ!s0'!tj/!t%+S1YO2S1ZO3S1[!sh-AgS1\!sh+!s0&MO2S1]O3S1^!sQ-C8S1_!sQ+!s0&EO2S1`O3S1a!sQ-DKS1b!sQ+b!tf+U!u>%cO3S1d!sV-E`S1e!sV+!s0&!u#$fO3S1g!sQ-G5S1h!sQ+h!ui5!s%>G!s/4!s5+!s8%A!wH@!s$72S1iO3S1j!#>I+LQ1MQ1Nf3!#3:U!s%~!s%~!s%n!#6/mS1k!sKE!s$~!s$$S1l!#3F$m!zn$m!|k&nO3S1o!yJ8P!sV%p!sV$p!|p&qO3S1r!sV8Q!sV%s!sV$s!#CgNG!{`-!s%%!#E3L2S1tO3S1u!tb8k!tb%v!tb$v!uj&wO3S1x!|6~!|6~!|6~!|6Y!s%~!s%~!s%Wl!zLF!s$~!s$~!s$~!s$WS1y!}m%z!}m$z!}m&{O3S1|!}j~!}j~!}jry!vcE!s$~!s$I!x0$}!x0$}!x0&~O3S20O2S21O2S22O2S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2f0Q1EQ1Fg00HIS2=g00HcS2>Q11!#\K'g00I=Q1FO4S2?!s<+!s^%O4S2@O3!#\]%2@g00JQS2A!sf/Q1IQ1JO4S2BQ!s@3SQ1VO4S2C!s@4!#Ft%ZO4S2D!sD4!#FP%]O4S2E!sD4!#FC%`O4S2F!sD4!#F6%cO4S2G!sD4!#E|%fO4S2H!sD4!#Eo%iO4S2I!sD4mQ1nO4S2J!s@4pQ1qO4S2K!s@4sQ1tO4S2L!s@4vQ1wO4S2M!s@4zQ1{O4S2N!s@4}Q1~O4S2Og00K1Q11O1S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3g00KQS2_!xZ%O2!xg-Q12f3O1O3eO3Q1<Q1KQ2<f!xj&g00KkS2`Q!yo%2?Q2B!sb,BQ2^O3Q2=!sE'B!sE3]O3Q!tD&BO2O3!sC/!tF3WQ2;f!yp&Q!tA0C!s],C!tA&`!tA-!sE1]!t`0C!sE3\!t`,C!t`%!sE/!tb3[Q2:f!{:-!tf1D!sa,D!tf6!sE1]!sE0C!sE3\!u,0D!sE3[!u,,D!u,'!sG/!u/3^Q29f!|}-!u/1E!sa,E!u/6!sE1!u/4!sE1\!sE0D!sE3[!uN0E!sE3Z!uN,E!uN,!sI/!uP3aQ28f!#31,!uP1F!sa,F!uP6!sE1!uP4!sE1!uP4!sE1[!sE0E!sE3Z!uo0F!sE3Y!uo,F!uo/!sK/!uq3dQ27f!#5^,!uq1G!sa,G!uq6!sE1!uq4!sE1!uq4!sE1!uq4!sE1Z!sE0F!sE3Y!v80G!sE3X!v8,G!v81!sM/!v:3gQ26f!#8T,!v:1H!sa,H!v:6!sE1!v:4!sE1!v:4!sE1!v:4!sE1!v:4!sE1Y!sE0G!sE3X!vY0H!sE3W!vY,H!vY3!sO/!v[3jQ25f!#;k,!v[1I!sa,I!v[6!sE1!v[4!sE1!v[4!sE1!v[4!sE1!v[4!sE1!v[4!sE1X!sE0H!sE3W!vz0I!sE3V!vz,I!vz5!sQ/!v|3oQ24f!#?K%!vx1J!s],J!vx6!sE1!vx4!sE1!vx4!sE1!vx4!sE1!vx4!sE1!vx4!sE1!vx4!sE1W!sE0I!sE3V!w?0J!sE3U!w?,J!w?7!sS/!wA3rQ23f!#CL%!wA1K!s],K!wA6!sE1!wA4!sE1!wA4!sE1!wA4!sE1!wA4!sE1!wA4!sE1!wA4!sE1!wA4!sE1V!sE0J!sE3U!w`0K!sE3T!w`,K!w`9!sU/!wb3uQ22f!#Gn%!wb1L!s],L!wb6!sE1!wb4!sE1!wb4!sE1!wb4!sE1!wb4!sE1!wb4!sE1!wb4!sE1!wb4!sE1!wb4!sE1U!sE0K!sE3T!x%0L!sE3S!x%,L!x%;!sW/!x'3xQ21f!#LY%!x'1M!s],M!x'6!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1!x'4!sE1T!sE0L!sE3S!xJ0M!sE3R!xJ,M!xJ=!sY/!xL3|Q20f!#Qe%!xL1N!s],N!xL6!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1!xL4!sE1S!sE0M!sE3R!xk0N!sE3Q!xk,N!xk?!s[/!xm-f!#W1%!xd1O!sT,O!xd6!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1!xd4!sE1R!sE0N!sE3Q!y'0O!sE3P!y',O!y'A!s]/!y,-O4!s$=g00LEf3f2O2ei261PpB2126i272HIpB0127i284RESV!s4$8i291L!s1$9o").
Qed.

                                                                                   
Lemma rng0 : forall (RNG : footprint) x, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) -> 0 <= x < 2 ^ 64 -> rng RNG x 0.
Proof.
  intros RNG x H0 Hx. split; [lia|]. split; [lia|]. intros b j H1 H2.
  assert (j = 0%nat) by lia. subst j. apply H0. lia.
Qed.

Section JHEAP.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_inU : forall t, In t A_J2P_U -> In t (ABase.al_U LL).
  Proof. intros t H. exact H. Qed.

  Lemma j_amp_traces : ArmStmtA.atraces_okA LL.
  Proof. apply Forall_forall. intros t Ht. apply j_inU. unfold A_J2P_U. apply in_or_app. left. exact Ht. Qed.

  Lemma j_amp_mtr : forall r, In r A_mainStmt.A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. apply in_or_app. right. apply in_or_app. left.
    apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_ftr : forall r, In r A_mainStmt.A_MN_FREE_RAS -> In [AFREE_PC; r] (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold A_J2P_U. do 2 (apply in_or_app; right). apply in_or_app. left.
    apply (in_map (fun r => [AFREE_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trm : forall r, In r SpineStmtA.A_TR_MALLOC_RAS ->
    In (AMALLOC_PC :: r :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) (ABase.al_U LL).
  Proof.
    intros r Hr. apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 3 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r; A_mainStmt.A_MN_TR_RA])). exact Hr.
    - unfold A_J2P_U. do 4 (apply in_or_app; right). apply in_or_app. left.
      apply (in_map (fun r => [AMALLOC_PC; r])). exact Hr.
  Qed.

  Lemma j_amp_trf :
    In (AFREE_PC :: SpineStmtA.A_TR_FREE_RA :: SpineStmtA.atr_unw LL (Z_to_bv 64 (usp - 128)) (Z_to_bv 64 A_mainStmt.A_MN_TR_RA))
       (ABase.al_U LL).
  Proof.
    apply j_inU. unfold SpineStmtA.atr_unw. destruct (_ <? _).
    - replace (bv_unsigned (Z_to_bv 64 A_mainStmt.A_MN_TR_RA)) with A_mainStmt.A_MN_TR_RA by (vm_compute; reflexivity).
      unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
    - unfold A_J2P_U. do 5 (apply in_or_app; right). cbn. tauto.
  Qed.

  Lemma j_amp_zal : In [AMALLOC_PC; A_mainStmt.A_DZ_MALLOC_RA] (ABase.al_U LL) /\ In [AMALLOC_PC] (ABase.al_U LL)
                    /\ In [AFREE_PC] (ABase.al_U LL).
  Proof. jconj; apply j_inU; unfold A_J2P_U; do 5 (apply in_or_app; right); cbn; tauto. Qed.

  Lemma j_arelro : ARep.arelro m.
  Proof.
    intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
    apply (j_img_none en inp w V m mo J ABase.ARELRO_LO ABase.ARELRO_HI ltac:(vm_compute; reflexivity)). rewrite wa_unsigned by lia.
                                                                                                                   
                                                         
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *. lia.
  Qed.

                                                               
  Lemma j_arng : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.arng LL RNG (jst LL).
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10.
    pose proof (j_space_rng en inp w V m mo J A_J2P_U) as (S1 & S2).
    unfold AHeapP.arng. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
    split.
    { intros c Hc. cbv zeta. unfold get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
      cbn [default aclass0 c_mapped_user c_mapped_free_array].
      unfold ARep.afreearr, ARep.aregion, K_REGION, K_FREEARR_OFF, shlen, K_NUM_CLASSES in *.
      change (Z.shiftr 0 3) with 0. change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616 in H0.
      change (2 ^ 47) with 140737488355328 in S2.
      split; [|split; [|split]].
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616. lia.
      - apply rng0; [exact H0|]. change (2 ^ 64) with 18446744073709551616.
        unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { unfold jst, ainit. cbn [a_nres]. apply rng0; [exact H0|].
      unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb].
      pose proof (j_V _ _ _ _ _ _ J 226%nat) as B. change (2 ^ 64) with 18446744073709551616 in B |- *.
      jpvar V J 226%nat P. lia. }
    split; [constructor|].
    intros c Hc. eapply rng_sub; [exact R10| |].
    - unfold ARep.aregion, shad, ASHOFF, K_REGION, K_NUM_CLASSES in *. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296. Z.div_mod_to_equations. lia.
    - unfold ARep.aregion, shad, ASHOFF, shlen, UWIN, K_REGION, K_SPACE_SIZE, K_NUM_CLASSES in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. change (2 ^ 32) with 4294967296.
      change (2 ^ 37) with 137438953472. Z.div_mod_to_equations. lia.
  Qed.

                                                                         
  Lemma j_arep : ARep.AREP AInstance.AHI LL (jst LL) jX m.
  Proof.
    pose proof A_J2P_U_len as HU.
    unfold ARep.AREP. split; [eapply j_awf; eauto|]. split; [eapply j_arep_rt; eauto|].
    split; [eapply j_ainstance; eauto|]. split; [eapply j_athread; eauto|].
    split.
    { intros c Hc. split; [eapply j_aregion_cells; eauto|]. split; [eapply j_afreearray; eauto|].
      split; [eapply j_aslots; eauto | eapply j_aslot_shadow; eauto]. }
    split; [cbn [ARep.ah_quar AInstance.AHI]; eapply j_aquar; eauto|].
    split; [cbn [ARep.ah_sec AInstance.AHI]; eapply j_asec; eauto|].
    split; [cbn [ARep.ah_depot AInstance.AHI]; exact (j_adepot en inp w V m mo J HAT A_J2P_U HU A_J2P_U_bud A_J2P_U_cnt)|].
    split; [exact j_arelro|]. split; [eapply j_arep_rt2; eauto|].
    split; [intros c Hc; eapply j_ashadow_avail; eauto | eapply j_arep_rt3; eauto].
  Qed.

                                                                                
  Lemma j_aheap : forall RNG, (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (ABase.al_t LL) 4096 -> rng RNG (ABase.al_ctx LL) 65536 ->
    rng RNG (ABase.al_nodes LL) 1048576 -> rng RNG (ABase.al_store LL) 8388608 ->
    rng RNG (ABase.al_space_beg LL + K_SPACE_SIZE) K_SPACE_EXTRA ->
    rng RNG (ABase.al_fake LL) 11571200 -> rng RNG (shad (ABase.al_fake LL)) (shlen 11571200) ->
    rng RNG (ALayout.al_dtls LL) 4096 ->
    rng RNG (shad (ABase.al_space_beg LL) - 4096) (shlen K_SPACE_SIZE + 4096) ->
    AHeapP.AHEAP_P AInstance.AHI LL RNG (jst LL) [] m.
  Proof.
    intros RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10. pose proof A_J2P_U_len as HU.
    unfold AHeapP.AHEAP_P. split; [exact (j_alayout_ok en inp w V m mo J HAT A_J2P_U HU)|].
    split; [exact (j_arng RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10)|].
    split; [exists jX; split; [exact j_arep | eapply j_ablocks; eauto]|].
    cbn [ARep.ah_fake AInstance.AHI]. exact (j_afake en inp w V m mo J HAT A_J2P_U HU).
  Qed.
End JHEAP.
