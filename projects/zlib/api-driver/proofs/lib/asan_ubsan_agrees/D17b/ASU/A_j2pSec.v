(* The secondary allocator at main's entry (ASec.ASEC_of at the initial state): well-formedness, the empty pointer array, the instance's cells by name, the first region's zero shadow, and a zero shadow outside the start-up hulls. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ASec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSh0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pSec () := KReplay.lz_vm "##[pC47Corelib4Init5Logic8eq_ind_rI!sD+7Numbers7BinNums1Z00K!sb19Datatypes3nat02!sEA1I!tH73and00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC<!sqZ4D17b4DUAU3Tr25AsanW4AImg5asegsC56Stdlib6ZArith6BinInt1Z3addK!vU?2!sD=8positive!sKI1!sKG3!wM<4list02I!w3_5Cells4cell00K!spk1C45stdpp9bitvector;definitions7Z_to_bv!w,>N02!wh=mul!v3B!z[92ex00I!ti@2bv!u~n4!z|rRep7junk_at!za@1K!}R<1C:!ta_3ASU8A_j2pSym>!}['_conv8!t$a2AS:MainExport2zvK!sun4zexp01!syu4!syu2!whltk6j_find!tso5mfact!yy:2eq!}24!}R-bool!#9m=!sF%!}r;q00C4!~q&5Lists4List7existsbI!uZu0!{8o9!sz$_eqb!xNe=MainFactsAsan>!sO$mem_facts!w_:x!~Yg7!yo$Kb8j_k!~X$!wr84True!xV4!sB/1C!#6ad8!#4%$wf!z-<3nat!#?sa!t9%:!t9%sizeC!t;;6length!t<f;!t<%bytes!wym9k!sw$_ok!vN<:comparison!}\>!sL/2!sLH3!#E{76!#E{$!yX85False00!s_89!sC$_ind!#>a;2le!sB<6of_nat!#?E<pow!#4q<list!#>`m5!tu=to!tu$!xol6!xo%!vq,!#6C$7ListDef6repe!t>g!#9s$Img;j_img!#I=%!s}nm!s|$overs!||`7InitMem:rw!|{%_b!#;ou3!#9;n8!#9;$ok!uoh?!#CF'recastC4ELinuxProcessSemantics?!s<2>Riscv!sE+@word_to_le!#4cj9!x[$Exit;ro_!#Or'!#>=6forallb!|6nimg_wr!|6;3seqK!#JbC!#LpAD!#Lp%_obligation_1!vUkBase2jV!tPA;bv_unsigned!xfK3Run5en_sp!tyo6jV_239!#MAo5ABase4al_VK!s~u7alayout01!#OFqSec9asec_inst!x}qL".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JSEC.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.

  Lemma j_ashz : ASec.ashz (jL (bv_unsigned (en_sp en)) V U) [] m.
  Proof using HAT HU J.
    intros x Hx HH _.
    pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (j_usp en inp w V m mo J) as (R & _). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    unfold ABase.AIMG_HI, ABase.KLS, K_HIGH_MEM in Hx. rewrite HAT in Hx.
    unfold ASec.astartup_hulls, ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes,
      ABase.al_store, ABase.al_fake, ABase.al_ptr_array, jL in HH.
    cbn [ABase.al_V] in HH.
    rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222 in HH.
    rewrite ?jV_239, ?jV_240, ?jV_241, ?jV_258 in HH.
    rewrite ?jV_323, ?jV_406, ?jV_485 in HH.
    rewrite ?jV_486, ?jV_503, ?jV_584 in HH.
    repeat (match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end).
    cbn [fst snd] in *.
    destruct (Z_lt_le_dec x (32768 * V 0%nat + 4096 * V 10%nat + -8388608)) as [Lx | Gx].
    -
      apply (j_shad_zero en inp w V m mo J);
        [ first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ]
        | first [ (clear - Hx Lx B208 B209 SP R B6 B6' B0 B10; lia) | lia ] |].
      intros bn Hin. unfold asan_vis_app in Hin.
      repeat (destruct Hin as [<- | Hin];
              [ cbn [fst snd zv]; intro Hb;
                first [ clear - Hb Hx Lx B209 SP R B6 B6'; lia
                      | match goal with N : ~ (_ <= x < _) |- False => apply N; clear - Hb B209; lia end ] |]).
      destruct Hin.
    -
      apply (j_stack_sh0 en inp w V m mo J). unfold j_shlo, shad, ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Gx Hx SP R B6 B6'. Z.div_mod_to_equations. lia.
  Qed.

  Lemma j_asec_inst : ASec.asec_inst (jL (bv_unsigned (en_sp en)) V U) m.
  Proof using J.
    ltac2:(KReplay.run1z (kr_t_A_j2pSec ()) [] "##l0p%1p%2p'2g0000g000NS10p,1Vg000lS11Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Hg001KS12O1O1O1S13!s/%!s3%4!s3,!s9'5!s93!sI56!sIC!s$~!s$~!s$~!s$vS17O1S18Q10g001jS19g002ES1:g003PS1;p,1mg004hS1<g005ES1=g005cS1>Q!s%$g006HS1?Q1?!s7$!s/+>!s81?!s8/g006mS1@!td9A!s=9BQ1=!t$'!t-/!sl$S1CO1S1D!sW+2S1Eg007RS1Fg0082S1Gg009<S1Hg00:FS1Ig00:lS1J!s|1>!s|,O1S1KO1S1LO1S1MO1S1NO1S1Og00;JS1P!ta4!s%%!sK$Q!sf%R!u8,Sf0O2O2O1g00;gS1TQ1GO1O3O4Q!wA$<Gg00<aQ1JQ!tE%UO1S1VQ1VQ1:Q!wT%Q1<Q!v%&Q!u]%WQ1FQ!uS$=DS1Xf0O1Q!t%-i203srtpB0120S1YO2S1Z!t>%>NS1[!s{2!v{/K!wG-2S1\!sG$!u|$]O3S1^Q19Q!sg@!wU$S1_!sj,`!sJ$RO1S1aO3S1b!sj$!uS6!y[/_!tV1c!ug%Q1XQ1IQ1Ug00?hS1dO2S1eO1S1f!sG'!s//!v0'S1gO3O3S1hO4S1i!u7>!u@/C!tQ-!tW+j!sV$!y2$kO3S1lO2S1mO2S1nO2S1oO2S1pO2i211z!wF$1g00@FS1q!ui/E!ts'H!uE$OQ1PQ1SQ18O2S1rO2!x=1Q1pg00@aQ!}S+B;S1s!#?9%CJS1t!wM4>!vm1!|n8O1S1uO2!t]$!st'D]Q1tQ1S!zo$F0Q17!un%vO2Q1rg00GCS1wp,2enp,3inpp,1wp,1Vp,1mp,2mop,1Jg00HUQ1uQ14Q1vO3S1xg00IiS1yg00JCS1zg00JcS1{O2S1|g00KCS1}Q!s>$K]S1~g00L9S20g00MMS21Q1x!tb$NcS22O3Q1{O3dO9Q1yQ10Q1EO2!s1'rO2O9Q1qQ1ZQ1og00PBS23!|`$YQ1eg00P\S24!u:CQ1WQ1gQ1qg00QoS25Q25g00RKS26Q26O4S27g00RgS28Q1gO1eQ!uT$T3S29Q11Q12O1O2Q1}Q29g00TRS2:!sO$g00U`S2;Q!w8$V@S2<!s>$S2=O2S2>O3dQ1|Q!v,'WOS2?Q1WQ2=O2!un%Q1}g00XcS2@g00YIS2Ag00YoS2BO3g00ZUQ2@Q2A!s+$@p-0f0g00[1S2CQ25Q2Ci221cn0112200030!s#$i231e!zs$3Q26Q2Bf0O6Q2Cg00[NQ2Cf0O2i241HpB2124i251x!sU$5S2Dg00[mS2EQ1dQ1WO2dQ2DQ2E!|s$Wg00\IS2FQ2>O1O2g00\i!zq'@O1O1!s3$N!z%$2GO2dO>O4!x1$^Q1nQ23g00]FQ1VO1S2HQ2H!|[/\!#5c']fS2Ig00_0S2JQ1]O1S2Kf0O2!#5s062bs!u-$6g00_PS2L!sk$6O2S2MQ!y0G!tA&Q2IQ2KQ!sf%!x>$Q2MO2O2!t@/S2N!u@$}Q29Q16Q2KO3Q25Q1yQ29Q2KO2!yd$Q28Q2N!y\%!sP%!yR'Q2:!s@$!t0'<!s4$S2OO2S2P!yC/Q2?!tX$O!y>+!wJ&dQ1\!wY1\Q2FQ2P!z`$!w81bQ1mQ23Q!w-4`!uk-JQ1aO1!vy3!vs+`a!|}$e!#EMR!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%w7!#=i8O1O1S2Q!sC=!s$~!s$~!s$~!s$~!s$~!s$dS2RO3S2Sg00a@!#;9D!#8L-!#9~$SO2!s'%!#;1,T!#:&+1~Q20g00bW!sc$<Q1`Q2F!#:c,TO1S2UO2S2V!#>7$WO2Q!#Cb+!#A9-cnQ1;!sg$U!sE,!#<B&2RQ2R!#<B/RO2S2X!#<E+TO1eQ2X!#<=,TO1Q2V!#;h0`!#;h+2W!#;[%?!#;[%iQ1lQ!#FvGe>Q1tQ1cO1Q13!s1$d!v9%Y!v92Q21Q2YO1!ui-O9g00fR!#<`$!t$$Q2YO4g00gg!#<u'c!wO,13g00i<!t7$!#Je$dO2O2S2Z!w\1[Q1hg00jD!sh'2Zf0!v~/k\!v7$9g00l8!wr$cQ2Ff0O1O2O1i271ipB0127g00mIQ12!x5'ZO2O!u5,5Q1q!wM$9!s+,25O2S2\O2Q26!sE&2\Q26Q27O4!wf%1h!#A,&H!uR$Vg00meQ1UQ1dg00nH!s1%O2O3S2]!sI%Q!s/0TQ1VO1O3!s$$!#Am$HQ2<!t$$!z&$[O1!yJ$y!xo'[!uQ$9!#FH$!#@}7j!#@}0kO1S2^!#A$8Q2L!sV$!ua$_!#DpG!t+/^!sf&!vr&_!#Dp4`!#Dp,5Q2^!{T0^!#Dp-`!#Dp,5!#Dp/`!#Dp/`O1S2aO2S2b!#Dp3jQ2a!#Dp5j!#Dp0j!~+$b!#Dp0!s$,g00o;S2cg010JQ1Og011!v6%!~K%dp,1VQ2QO3g011fQ!s7%O2O6!#Uu1!#S28g0139g014QQ2c!sc+Q1{p,1UO3Q2Q!vd%!#SP3O2eg015ng017J!s_&!sZ%p,1mO2eo").
Qed.

  Lemma j_asec : ASec.ASEC_of (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) jX m.
  Proof using HAT HU J.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & S3 & S4).
    unfold ASec.ASEC_of. replace (AHeapP.sec_chunks_of (jst (jL (bv_unsigned (en_sp en)) V U))) with (@nil achunk)
      by reflexivity.
    unfold ASec.ASECc. repeat (match goal with |- _ /\ _ => split end).
    - unfold ASec.asec_wf, jst, ainit. cbn [a_ptr_array a_nres a_nsec length Z.of_nat].
      repeat (match goal with |- _ /\ _ => split end); try reflexivity; try lia.
      + exact (j_alayout_ok en inp w V m mo J HAT U HU).
      + constructor.
      + exact ASec.sec_disjoint_nil.
    - exists []. unfold jst, ainit. cbn [a_nsec a_nres map]. repeat (match goal with |- _ /\ _ => split end).
      + constructor.
      + unfold u64arr. cbn [u64s length]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239. split.
        * apply bytes_at_nil. lia.
        * unfold wr_at. cbn [Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. exfalso. lia.
      + exists []. apply rw_cells_nil0; [reflexivity|]. jpvar V J 226%nat P.
        unfold ABase.al_ptr_array, jL. cbn [ABase.al_V]. rewrite jV_239. lia.
      + intros i ch H. destruct i; discriminate H.
    - exact j_asec_inst.
    - unfold ASec.aprim0, K_REGION. change (2 ^ 32) with 4294967296. unfold shlen.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      apply (j_azero_space en inp w V m mo J HAT U); [lia | unfold K_ALIGN in SAL; Z.div_mod_to_equations; lia
                                                    | Z.div_mod_to_equations; lia
                                                    | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia].
    - exact j_ashz.
  Qed.
End JSEC.
