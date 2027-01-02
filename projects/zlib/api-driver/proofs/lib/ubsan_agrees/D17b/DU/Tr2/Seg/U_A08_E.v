(*                      (                  ;                     , for                   ): STAGE E of r2 UBSan arm 8
   [def_header] (         UBSAN, pin                     , lps         ), target_run+0x1720 .. target_run+0x177c.
     u8_extra_of_name : a8_name_stmt librep hp -> a8_extra_stmt librep hp
   (statements:          's SegUA08.U_A08_stages, read only).                                              dhdr_extra (      ;
   plain-tactic source w2, read through the replay filter): the extra's flag; no extra -> the name stage at once; an extra ->
   dsl_take(V, 256, &n) with n at SPF+1152, the inlined dsl_dup (n > 65536 -> no extra; dsl_zalloc(V, n); NULL -> no extra;
   memcpy when n <> 0), the two stores [sd s3,24(s0) ; sw a0,32(s0)], the name stage.
   r2 UBSan differences: the flag, the take, the grant and the copy are CALLS: du/dsl_flag_spec_r2 (PROVED,
   dsl_flag_spec_r2_proof; model PA_model.flag_sim), du/dsl_take_spec_r2 (PROVED, dsl_take_spec_r2_proof; model
   A26_sim.take_sim), du/zalloc_siteA_r2 (PROVED, zalloc_siteA_r2_proof, run at the PINNED relation du/LibRepPin_r2.librepPin
   with its laws pin_frame / pin_vm / pin_arena: the grant joins [pre], as SegUS05J.U_A08_NC.cstr_a8K), the built
   D17b/DU/F_memcpy.memcpy_spec. Machine segments:          's us11 .. us14 (SegUA08.U_A08_seg). a8K across the flag by
   SegUA08.U_A08_stages.a8K_callV; across the zero store and the take by a8K_callL (below: a8K_callV with the out word n at
   SPF+1152 in the footprint, the 56 local bytes re-formed); across the copy by a8K_storeB (below: a8K_storeH for a store into
   another block of [pre]); across the two stores by a8K_storeH.
   Small lemmas restated under their source names (RULING    ): rw_catO, rw_bandO (11-15 P_dhdrO_e.v:72-82); munch_catO,
   zgrant_mfO, zgrant_dinvO (            SegUS05J.U_A08_cstr f40eb529; 11-15 A_cstrGO.v l.63-112); a8_struct_keepO,
   hbufO_keepO, flag_okO, in_pre_heapO, pre_rangeO, heap_apartO, hbufO_storeO, a8_bands_siteO (SegUS05J.U_A08_NC af6c0ca9;
   11-15 P_dhdrO_site.v:83-403, P_dhdrO_n.v:61).
   SECTION HYPOTHESES: LR_FRAME (arm_machP lr_frame shape), MALLOC : rmalloc_stmt, TW : towrite_stmt (as SegUS05J.U_A08_N). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres U_u8 H_u16 H_take H_stage A26_sim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2 dsl_take_spec_r2 dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zalloc_siteA_r2_proof u8_pre_ofA_r2_proof dsl_flag_spec_r2_proof dsl_take_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_core U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A08_E () := KReplay.lz_vm "#%/tI;9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr28ArmStmtP5actxP00I9!swU7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?!sD?Z00I:!vJU8Zlib!xq$zmodel6ZIface5zstrm!syi<Deflate!yy$=d!s3%_!z$&!v0<4list!zH`<!s,%Blocks5block!|2W4!uA$P!|/%!s,%!|{a7VmCells3vmc00C!~fk8pactx_okC<!sxa3Seg<U_A08_stages3a8K!wNW3Lib5Frame5munchK!xZA2!xz=prod!}\/!sF81!t-B1!u:bwmonoC:!v{]5DUImg5psegs!tZ[3Mem7mem_invC46Stdlib5Lists4List2InC5!s=&6ZArith6BinInt1Z2le!|]k8blk_size!#68=Z02!tY<3add!tZpaddr!yV25Logic3and!#3m3!sA%2ex!#3gX!~$4VATC!#=fm_sp!sudPSp!zu$7P_V_OFF!u^_5VmRep6vm_rel!u_l6ac_pay!svpcfgI!u_d5vm_wf!#7Am;PCONSTS_any!wNe;arena_chain!z|g8mv_!sy$C!#Dpd7d!sq&!#71:3app!vvl:scratch_ok!#7>^=R!#3U$_iface5RHEAP!~,plb!#4-9q00!#=Db5Sites<LibRepPin_r29pin_names!#CEV6Common3Dsl8Dsl!#A-$handle!#6+`!y9&3d_h!smit!smf8d_blocks!x_l3pws!~Ce>!zP$inj_cells!#?]d:PAEF_BLOCK!sse8!ss$EXT!sq_:StdioFiles;stdout_fi!#@1X!#Hr-5ps_so!#B>^8bytes_at!tY\5!uQ$8to_!sq$!zff6d_prog!spf5d_cfg!#<dobuf!w|^relim7zlength!w~[4Step8rw!|=e:!#8\%Rep6RERRNOI!tbZ5Cells4cell00K!skf2!#;+`D!sG$!#;+$@!}$&ptr!vQ&!y#k=prelro!s|%0!x>[!#N2$3stk!#<xp!#O#_;!y1&Tree8rauxv_o!tnqab!#VX_ArmSpec4dinv!#WKaArmKitP2mf!#^]>!#]r+1!#OR+N!#OR'Nat1N2ltC!#?ndBytes4nthNC!#@ci7h_emptyK!#A[q1C!#c:]5K_DEFK!#a^B1K!#dFc3!#Ti?1!#F08or00!#U';4land!us_8DEF_USED!v``WB_OF!#^Cf:!#^C$head8a8_band!#5}l5pres!#K,l7winArmP!wc<6modul!#AN[8RunConst4ATO!u,m;ARM_STACK_P!#XAk:P_TR_FRAME!#\o<pow!v&d7ATOP_!vsf!so%hi!ztc2Sp9PA_fr_lib;!#[@%_val!#aa69in_or_appK!~J;2!s@<1!#<6^>!#Sw/PGRHEAP!#NF$_range_proof!#U&l<r!t'-!#dN=!#IhW!#8Z%7RunDraw:atop!t8&!w<'9micromega;ZifyClasses7rew_iff!#6O<of_N!skB5mkrel!si34Znat3N2Z6inj_ltK!#V~:1!s`<9is_nonneg!tn<>pow_po!sN'!#9%74True!#9'=:pow!t6'!u`59SatDivModCZ_mod!sP&!tgC7div_modC!#g87not!~v=mul!sC=div!sC<=mod!v'$bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=!#oa[9LiaTuning9zify_doneI!wm5:ZM!zZ,!uf$!t2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#A};3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#wG<uni!t\?4kind!vD8!t|37!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!#yT>!us$1!#I&C2!tZE!sIF3!sIE5!vbF5!ulI3!sqF!sJG6!t=I5!z?<8B!sq&!sH6!}L-CZ!sT$Checker_sou!zt?bool!$#=>!sF$1!t@A=!t@0!sR6!}d&4f!|O5!#7I$5False00C=!#Kyd7!#Ky$E3U8E;heap_apartO!#;O78eq_ind_r!#CRmH!#CR,s_nodup!#CS$!#44'!#EX,5NoDup00!tl,!sC%7ListDef3map!#BpW!#~d56blk_i!#>P86!v#%!#GK7app_assoc!#Hje7PA_minv?!v6%map_split!#ImoE!#xm,!wN'of!#Npk?!t,%!t#,!#<3;fst!vp77m!zT$p!s_=s!wQ9!s_$map!sB7<app_inv_head!#A?73an!$2A4!$+6+!$2;aB!#hH&_transpor!#tK_!#}1&6v!#er$!sqf5VSIZE!u\a=disjoint_from!#Vi<of_n!#pLX!#ih+:!vm%size!uug;v!sv-!$0&l!$'^$!|kl4ac_k!tml;P_BANDC_OFF!s{l<const!#mJ%!#ZQnBAND!txp;!tx/!vrrB!vr|B!$B]sB!#8_-store8!#:jm;bptr_eq_dec!#@m16Specif7sum!#BH$!tEn=!#<1+inj!#hC_zt_in_ok!sk_9zt_out!slb:zt_dict!t[fw!uI%!$'pc<PDSL_STATICS!#zbf1C!$SU?7Z_to_bv!t9g5!#?I13Nat;of_num_uin!#Y#26!#ol$4uin!#O547Decimal!sD%:!sD@3!sD@;!sD@4!sD@!tdA8!sD@5!sD@6!sD@9!#a\75Nat!#a^/!#B;66or_ind!#K%mA!#K%$fram!#gO%!u2,!#J^06Fora!$%nd!tL/@rclient_write!|qb!$,A,5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSP!w}C1!#Obd!w{%8!#Lx&!#C/k9lib!$F$%!$0ak9PLIB_W_LO!szuHI!#H\Z3Mem2wa!#JW`7outside!#RGo<In_!wM,!#9L?;bv_unsigned!v#_;wa!sn+!#_nD7!#:cf4!#Ll^!$=I%9d_sched32!ssi!|i%n!$1Lkbyte!$1Lj9!u`$_ext!#a-;3nat!#\c-!sE26!$?0%!#>{43sub!#s@=ax!sC=sub!#;e77iff_sym!#<O=7inj_iff!#xWA6mkapp!$^q+5!sn$8PeanoNa!u6<!t7-;inj_sub_!u@?8max_spec!#8\_!$I1+:file_!#X5[!$GU,9so_active!sob6so!$Ei_!$I4%so_first!uMflbf_nl!#dU:6!t5$n!#i>A2!#]xa!$LC&!#]x,!#7tn?!$L[&_!}5&!#;Jk;PGOT_STDOUT!#?8]9!#@O'2wz!tlm=P!th%_CONST!#>8nRELRO!#?4q!sz%!#?4\6MState<!#<3&_lit!zVaFstk!zQ,_!#c$&!uk_!$Hu->!$Hu&!#K6$!s}_!$Y>%RAUXV_CELL!$7TppresP!v$%!$>Tlp!#L\$C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!#8wi;GLOBALS_!$>~n6plib_w".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** both zlength's and the byte alias, unfolded (for lia; 11-15 P_dhdrO_c.v:73) *)
Local Ltac zl8g := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte].
Local Ltac zl8h H := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in H.

(* ===================================================================== *)
(** ** small facts (memory and model only; RULING    )                    *)
(* ===================================================================== *)
(** 11-15 P_dhdrO_e.v:72: two adjacent cell runs are one *)
Lemma rw_catO : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

(** 11-15 P_dhdrO_e.v:77: a run is one byte cell of its size *)
Lemma rw_bandO : forall m A cs k, rw_cells psegs m A cs -> cells_size cs = k -> exists bs, rw_cells psegs m A [CB k bs].
Proof.
  intros m A cs k R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** SegUS05J.U_A08_cstr munch_catO (11-15 A_cstrGO.v l.76) *)
Lemma munch_catO : forall (W1 W2 : list (Z * Z)) (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x O.
  assert (OO : outside W1 (bv_unsigned x) /\ outside W2 (bv_unsigned x)).
  { clear H1 H2. induction W1 as [|[l h] W1 IH]; cbn [app outside] in O |- *; [split; [exact I| exact O]|].
    destruct O as [Oa Ob]. destruct (IH Ob) as [X Y]. split; [split; [exact Oa| exact X]| exact Y]. }
  destruct OO as [O1 O2]. rewrite (H2 x O2). exact (H1 x O1).
Qed.

(** SegUS05J.U_A08_cstr zgrant_mfO / zgrant_dinvO (11-15 PA_zsite zgrant_mf / zgrant_dinv) *)
Lemma zgrant_mfO : forall (d : DS) p t, d_pc d <= d_fe d -> ArmKitP.mf 0 d (zgrant d p t).
Proof.
  intros d p t PCF. unfold zgrant. constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

Lemma zgrant_dinvO : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> vm_wf (zgrant d p t) -> dinv (zgrant d p t).
Proof.
  intros d p t [WF LV AR H0 BY IDS] TR WF'. unfold zgrant in *.
  constructor; cbn; try assumption.
  - unfold arena_total in *. cbn [fold_right fst snd] in *. lia.
  - constructor; [cbn; lia| exact AR].
Qed.

(** SegUS05J.U_A08_NC a8_struct_keepO (11-15 P_dhdrO_site.v:83) *)
Lemma a8_struct_keepO : forall (m m' : mem) (hb : block) tx tm xfl osv xl hc pe pn pc, blk_size hb = 96 ->
  a8_struct m (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
  (forall A0 cs, rw_cells psegs m A0 cs -> blk_addr hb <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr hb + blk_size hb ->
     rw_cells psegs m' A0 cs) ->
  a8_struct m' (blk_addr hb) tx tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' hb tx tm xfl osv xl hc pe pn pc HBS (S1 & S2 & S3 & S4) K. rewrite HBS in K.
  split; [apply (K _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S2); [lia| unfold midT; cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S3); [lia| cbn [cells_size csize Nat.add]; lia]|].
  apply (K _ _ S4); [lia| cbn [cells_size csize Nat.add]; lia].
Qed.

(** SegUS05J.U_A08_NC flag_okO (11-15 P_dhdrO_n.v:61): V's reservoir is in range (from the relation) *)
Lemma flag_okO : forall hp (PAY CFG : Z) (dC : DS) (cC : vmc), vm_rel hp PAY CFG dC cC -> vm_wf dC -> flag_ok cC.
Proof.
  intros hp PAY CFG dC cC REL WF.
  assert (EBN : mv_bits cC = d_bits dC /\ mv_nbits cC = d_nbits dC).
  { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
  destruct EBN as [EBT ENB]. unfold flag_ok. rewrite EBT, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)].
Qed.

(** the struct's first 12 middle bytes (the extra pointer at h + 24, extra_len at h + 32), read and re-filed *)
Lemma midT_split_x : forall pe xl pn pc,
  midT pe xl pn pc = [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl)]
                     ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)].
Proof. reflexivity. Qed.

Lemma midT_ext_cells : forall (m : mem) A pe xl pn pc, rw_cells psegs m A (midT pe xl pn pc) ->
  rw_cells psegs m A [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl)].
Proof.
  intros m A pe xl pn pc H. rewrite midT_split_x in H. apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H _]. exact H.
Qed.

Lemma midT_set_ext : forall (m m' : mem) A pe xl pn pc q k, rw_cells psegs m A (midT pe xl pn pc) ->
  munch [(A, A + 12)] m m' -> wmono psegs m m' -> rw_cells psegs m' A [C8 (Z_to_bv 64 q); C4 (Z_to_bv 64 k)] ->
  rw_cells psegs m' A (midT q k pn pc).
Proof.
  intros m m' A pe xl pn pc q k H MU WM C. rewrite midT_split_x in H |- *.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H2].
  cbn [cells_size csize Nat.add] in H2 |- *.
  apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact C|].
  eapply rw_cells_transport; [exact H2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
Qed.

Section U8E.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.

  (* ------------------------------------------------------------------- *)
  (** *** blocks of [pre] (SegUS05J.U_A08_NC; 11-15 P_dhdrO_site.v:159-235) *)
  (* ------------------------------------------------------------------- *)
  Lemma in_pre_heapO : forall (LB pre LA0 LBL : list block) b, In b pre -> In b (LB ++ (pre ++ LA0) ++ LBL).
  Proof using Type. intros LB pre LA0 LBL b Hb. apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. Qed.

  Lemma pre_rangeO : forall st (LB pre LA0 LBL : list block) m b, RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In b pre ->
    0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
    /\ (blk_addr b + blk_size b <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr b).
  Proof using Type.
    intros st LB pre LA0 LBL m b HP Hb.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heapO LB pre LA0 LBL b Hb)) as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [exact R3|]. split; [exact R4| exact R5].
  Qed.

  Lemma heap_apartO : forall st (L : list block) m b b', RHEAP st L m -> In b L -> In b' L -> b <> b' ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using Type.
    intros st L m b b' HP Hb Hb' NE. apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st L m b b' HP Hb Hb').
    intros E. apply NE. eapply nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb| exact Hb'| exact E].
  Qed.

  (** a filed buffer rides a store into another block of [pre] (11-15 P_dhdrO_site.v:222) *)
  Lemma hbufO_storeO : forall st (LB pre LA0 LBL : list block) (m m' : mem) o b p (hb : block) l h,
    RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In hb pre -> (o <> None -> b <> hb) ->
    blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' -> hbufO m pre o b p -> hbufO m' pre o b p.
  Proof using Type.
    intros st LB pre LA0 LBL m m' o b p hb l h HP Hhb NE L1 L2 MU WM HB.
    unfold hbufO in *. destruct o as [bs|]; [| exact HB].
    destruct HB as (Hb & Ep & Sz & RC & FB & LN).
    split; [exact Hb|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    assert (NEB : b <> hb) by (apply NE; discriminate).
    pose proof (heap_apartO st _ m b hb HP (in_pre_heapO LB pre LA0 LBL b Hb) (in_pre_heapO LB pre LA0 LBL hb Hhb) NEB) as D.
    cbn [disjoint_from cells_size csize fst snd]. split; [| exact I]. lia.
  Qed.

  (** the bands across a site: [SPF, V) by the site's transport clause, the locals by its window (11-15 P_dhdrO_site.v:403) *)
  Lemma a8_bands_siteO : forall F (m m' : mem) hnv, pactx_ok F -> a8_bands F m hnv ->
    (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs) ->
    presP F (winVP F) m m' -> a8_bands F m' hnv.
  Proof using Type.
    intros F m m' hnv AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SLc)) TRC PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    split; [exists scr; apply (TRC _ _ S0); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists sc2; apply (TRC _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists sc3; apply (TRC _ _ S2); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [apply (TRC _ _ HNb); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists h2; apply (TRC _ _ SH); [lia| cbn [cells_size csize Nat.add]; lia]|].
    exists loc. eapply rw_cells_presP_keepO; [exact SLc| exact PR| lia| cbn [cells_size csize Nat.add]; lia|].
    intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn [cells_size csize Nat.add] in Ha. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** a8K across a call whose footprint also holds the out word n at SPF+1152 (         's a8K_callV, the locals band
          handed back by the caller) *)
  (* ------------------------------------------------------------------- *)
  Definition a8_callWL (F : actxP) (W : list (Z * Z)) : Prop :=
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF + 8)) W.

  Lemma a8_callWL_disjoint : forall F W A n, a8_callWL F W -> ac_sp F <= A ->
    (A + n <= ac_sp F + P_V_OFF \/ ac_sp F + P_LOCALS_OFF + 8 <= A) -> disjoint_from W A n.
  Proof using Type.
    intros F W A n H. induction H as [|[l h] W' H1 H2 IH]; intros HA HB; cbn; [exact I|].
    split; [cbn in H1; unfold P_V_OFF, P_LOCALS_OFF in *; lia| exact (IH HA HB)].
  Qed.

  Local Ltac trWL X MU WM CW := eapply rw_cells_transport; [exact X| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| lia| unfold P_V_OFF, P_LOCALS_OFF; cbn; lia]].

  Lemma a8K_callL : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC dC' : DS) st (mC mC' : mem) (cC cC' : vmc) W,
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegs mC mC' -> a8_callWL F W -> mem_inv psegs mC' -> stk psegs mC' (ac_lo F) (ac_sp F) ->
    VAT psegs mC' (ac_sp F + P_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' ->
    mv_arena cC' = mv_arena cC -> pws cC' = pws cC ->
    d_arena dC' = d_arena dC -> d_h dC' = d_h dC -> d_t dC' = d_t dC -> d_blocks dC' = d_blocks dC ->
    d_prog dC' = d_prog dC -> d_cfg dC' = d_cfg dC -> d_sched32 dC' = d_sched32 dC -> d_alloc_n dC' = d_alloc_n dC ->
    dinv dC' -> ArmKitP.mf 0 dC dC' ->
    (exists loc : list byte, rw_cells psegs mC' (ac_sp F + 1152) [CB 56 loc]) ->
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC' st mC' cC'.
  Proof using LR_FRAME.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W AOK K MU WM CW MI' ST' V' REL' WF'
           EAR EPW EA EH ET EB EP EC ES EN DI' MF0 LOC'.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF + 8)).
    { unfold wbelow. eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. lia. }
    assert (ABO : arena_blocks_of b LA0).
    { pose proof (arena_chain_blocks_of _ _ _ _ CH) as X. unfold arena_blocks_of in *. rewrite PA in X.
      rewrite !map_app in X. unfold pin_names in X. rewrite map_map in X. cbn in X. eapply app_inv_head. exact X. }
    split.
    { exists LBL, errv.
      split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
      split. { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp.
               split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BANDC_OFF; lia| left; unfold P_BANDC_OFF; cbn; lia]]|].
               split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BAND_OFF; lia| left; unfold P_BAND_OFF; cbn; lia]]|].
               eapply rw_cells_transport; [exact B3| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BANDB_OFF; lia| left; unfold P_BANDB_OFF; cbn; lia]]. }
      split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply (scratch_ok_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
      split; [rewrite EA, PA; reflexivity|]. split; [rewrite EH, PH; reflexivity|]. split; [rewrite ET, PT; reflexivity|].
      split; [rewrite EB, PB; reflexivity|].
      split. { rewrite EPW. apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR); [| exact ABO].
               intros a Ha. apply MU.
               assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
                 - destruct Ha as (b0 & Hb & Hr).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
                 - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb.
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
               unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
      split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
      split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
      split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      rewrite EP, EC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
      split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
      split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    split; [exact DI'|].
    split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF| exact MF0| lia| lia]| lia]|].
    split; [exact SLT|]. split; [rewrite EH; exact NTH|]. split; [rewrite EPW; exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
    split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & _).
      split; [exists scr; trWL S0 MU WM CW|]. split; [exists sc2; trWL S1 MU WM CW|]. split; [exists sc3; trWL S2 MU WM CW|].
      split; [trWL HNb MU WM CW|]. split; [exists h2; trWL SH MU WM CW|]. exact LOC'. }
    eapply presP_trans; [exact PRA|].
    eapply (presP_armA F st (pre ++ LA0) LBL mC mC' W []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
    eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. unfold P_V_OFF, P_LOCALS_OFF in H. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** a8K across a store into the payload of a block [nb] of [pre] (         's a8K_storeH, any small block of [pre]) *)
  (* ------------------------------------------------------------------- *)
  Local Ltac keepA H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; split; [| exact I]].
  Local Ltac img_unf := unfold PGOT_STDOUT, PSTDOUT_CONST, PAEF_BLOCK, PAEF_EXT, RERRNO, PDSL_STATICS,
                          PRELRO_LO, PRELRO_HI, RAUXV_CELL, PLIB_W_LO, PLIB_W_HI in *.
  Local Ltac stk_disj := cbn; split; [| exact I]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF, VSIZE in *; lia.

  Lemma a8K_storeB : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC mC' : mem) (cC : vmc) (nb : block) lo hi,
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch [(lo, hi)] mC mC' -> wmono psegs mC mC' -> mem_inv psegs mC' ->
    In nb pre -> blk_size nb <= 4096 ->
    blk_addr nb + 16 <= lo -> lo <= hi -> hi <= blk_addr nb + blk_size nb ->
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC' cC.
  Proof using LR_FRAME.
    ltac2:(KReplay.run1z (kr_t_U_A08_E ()) [] "#CVTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3p'4g0000g001Ag002MS10g003VS11g004WS12O3S13g005ZS14g006=S15g006[S16Q!s%1g007@S17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g007eQ14Q15Q!sM%?O1S1@O1S1ApB1000S1Bg008GS1Cg008eS1DQ!s%'g009Cg00:Vg00<7S1Eg00<WS1FO1Q13Q1FQ1EQ!s4&g00=eQ1BQ!sw$>n!sD$!sl&@8S1Gp,2rcfEO2g00AJS1H!s7$p,6librepp,2hpfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f4OEg00B_g00CcS1Ig00DCS1J!t;%O2S1Kg00DcS1L!s9%f3f2O4g00ECS1MQ1KO1S1NO3f7f6O3g00Ecg00FgS1Of8f7!s9$GoS1PQ1Of8!t}$I3S1QQ1Ff7f=!sF$IJS1Rg00IfS1Sf8O1g00K7S1TQ!ww4Q1<!wr%UO1S1VO1S1W!s7%XO1S1YO2Q!sq$KUS1Zg00L2S1[f9O1Q1TQ!xE%\O2f8!sN$f9f8O2S1]!s2$Q1ZQ1[f;O1Q1Sf;O1O2S1^!u$$MCS1_g00M^S1`!wl,!s-'`Q1>!s%$_g00N8S1aQ1OfAQ!tP$O@S1bfQ!uK$POS1cO2f?O4!sS%Q`S1dQ11Q12!wx$g00RiS1e!sV&T9S1ffQO1fCf?O7!sZ%UIS1g!sZ%fCO3!s;%VSS1hfQfAO2!s7%WhS1i!tU$g00Y6S1jf?!sz$ZCS1kQ10!sh+4S1lg00[NS1mQ1FfDfGO3S1nO5!sp%[kS1ofAfCQ1n!t=']?S1p!zA%BQ!s]$g00^OS1qfQO1!s8%Q1nf1O3O3fA!ue'_^S1r!vV$J!tP$!yw$sO1S1tQ1l!s]$sg00`8S1ufDO1Q!tx/FO4S1vO3!tR$Q!sn$g00aUS1wQ12!xs%xg00bfS1y!uW0Q!s6/!sm$z!sk,1g00cmS1{!sY2{!sY2|!tF-!u6$CQ1sO2O1S1}g00e4S1~!si2~!si120!si$!}Z+fAfFg00f@S21f?O1fGf1!w;'gMS22!sb%Q1Og00h^S23g00ikS24fAfC!x}'k6S25!xT$lIS26fBO1!xr'mOS27!zI&!yi'nTS28g00o\S29!xu12:O1!wp$Q!s\+!z;$Q28g010fS2;!sW2<!sW'1RQ1[g011oS2=fQ!wS$2>!sf&!t]$!sI$Z!s8&g013?S2?Q1DQ2<O2O2!to&!sQ0!s8$Q!sL&:!sL%ZQ2>Q1SQ!t4'!s<%_g014GS2@!{W&15MS2AQ1Ig016[S2Bg017`S2Cf0O1Q1MQ2BO1O3S2D!zX&18eS2EfAO1!s5%:@S2F!s5&Q!#4j$!|h'1;WS2G!t7'<YS2H!{Z%!~C$O4g01=hS2I!|+%Ag01?9S2J!sC$3O2!s$Qi204errvpB0120O2i213LBL!s5$!xU'1@HS2K!u2,ASS2LQ1TQ16g01B\S2MQ!#;$%2NO1S2OfNfA!~$&1CAS2PfLQ15!#5u$2Q!wJ&rQ!|f&g01C]S2R!s6'fL!|^0A!ui$DjS2S!}=%4g01F:S2TQ12g01GKS2Ug01HMS2V!s9%HoS2WfGfFO2O2fJO4!|i,DQ2RQ1DfLQ21f=!tK$J2S2XO4fH!u%'JPS2Y!sT%g01JjS2ZfJg01KHS2[O2Q2XO3Q1Rg01LMS2\fJ!#8L$2M!s%&!v'']O1S2^O1S2_O!y]%Q!s~'fI!sl&!s3&1T!s\%3!v;&QQ1FfCfB!u//1SfC!#9^%!#:N,!w9%`O1S2aO1S2b!tJ%c!uC'MOS2d!yB%Of?fK!v]$NgS2efOg01P6S2ffOO1fMf?O4!y:7Q!#>:8PfOfNfMfLfKfJfIfHfG!#>N/?f>OEf8Q!#:o@Q!#:j$C!}G$bfSO1Q1cO2!#7y%Q!#:[/Q1e!sG%ffSO1fEfAO7!sK$!#:L&E!vM&hfSfC!vh&i!t,&j!{#%!#8>,EO4S2g!#9B$fFfIO3S2hO5!s\$ofCfEQ2h!sw&!#:%%D!#9o&q!tV%!s3$2h!#9|%C!u%&rQ1tQ!t#&sQ1ufF!tG2HO4S2i!#9_-x!{X0!tg$j!s90!sY$k!#9K,!#96/E!#9F1!sT$l!sT,}!#8y/E!#911!sT$m!#911CfHQ21fAO1fI!#9+%Q!#9#,Q23Q24fCfE!wI%25fCQ26fD!#6a&!#80$C!wy'28Q!#8\-!uX$n!#8\0C!xF&!sR$;!sR2o!#8W/Q2=fS!{N%p!s\&!#8R1S!#8#+o!{&%e!sL4e!sL/nO!#8M&p!#8M%S!#8M,Q!#8H$CQ2AQ!#7z%Q2E!}E%_Q2F!s0'!#7p$!z9&!#7k$CQ2H!yD%!{D$O4Q!#7a&CQ2J!s9$!#7\S!#7T&!#7M+!|rGD!|r&T!|r'B!|r:!sG$ffTO1fFfB!|r2F!|r+TfD!|r/DQ1jfBO1Q1v!|b&GfJO3S2q!|b+DfFQ2q!|b1E!|b,T!|b,q!|b&D!|b/!t#&!|b$G!|b2IO4S2r!|b2z!|R0!sI$s!|R0|!|E0!sG$t!|E/20!|80!sG$u!|82DfIQ21fBO1fJ!|8=DfF!|8+DQ26fE!|81D!w?'!|82FO4S2v!|81D!wd&!|83!sR$w!|84T!|8%x!s\&!|82T!{j,wO!|8&!sL3e!sL/vO!|8'x!|8&T!|85D!|82D!|8+D!|8/D!|8/DQ2H!xr%!zb$!|8-DQ2J!s9$!|8b!t:$KfE!t[&LQ2OfR!#9+&2PfPQ!#@+4Q!#@#,PQ2jQ!#?m'Q2TQ12Q2UQ2V!s/$WfKfJO2O2fN!#?Y6P!#6O%Q2XO4fL!tD&!#>O%Q2ZfNQ!#?E-Q2\fNO1Q!#>{5M!#>{-M!#>{8G!}`+!#>{&GO1Q!#>V%Q!#>Q&SfCfOO4Q2efSQ2!#<F$QfC!#>GOTfSfRfQ!#>O;CfBOE!#We$f0!#4N=F!#4N%V!#4N&D!#4N9!sG$ffVO1fHfD!#4N1H!#4N'VfF!#4N-FQ1j!z<$2i!#4N%IfLO3S2y!#4N'FfHQ2y!#4N0G!#4N+V!#4N+y!#4N%F!#>2/i!#4N+I!#4N1KO4S2z!#4N02k!#4N/!sI${!#4N-2l!#4N/!sG$|!#4N/m!#4N/!sG$}!#4N1FfKQ21fDO1fL!#4N<FfH!#4N'FQ26fG!#4N0F!w?'!#4N1HO4S2~!#4N0F!wd&!#4N2HO4S30!#4N3VO1O1S3!xB'!#4N1V!#4$'30!zC%e!sL4e!sL-2~!sL%ZQ31!#4N%V!#4N4F!#4N1F!#4N'F!#4N-F!#4N-FQ2H!xr%!zb$!#4N,FQ2J!s9$!#4N[!{u6G!{u&W!{u'E!{u:!sG$ffWO1fI!#Bn&!{u+I!{u+WfG!{u/GQ1jfEO1Q2r!{u&JfMO3S32!{u+GfIQ32!{u1H!{u,W!{u+32f2!{u$G!{u0r!{u,J!{u2LO4S33!{u2s!{u0!sI$4!{u0t!{u0!sG$5!{u0u!{u0!sG$6!{u2G!#Oa$EO1fMf2!{u;GfI!{u+GQ26fH!{u1G!w?'!{u2IO4S37!{u1G!wd&!{u3!sR$8!{u4!#bM$39!s\&!{u2W!{u,8O!{u&!sL3e!sL/7O!{u'9!{u&W!{u5G!{u2G!{u+G!{u/G!{u/GQ2H!xr%!zb$!{u-GQ2J!s9$!{uZ!t2$K!#6A$!#==&V!{0'2PfT!#==ATQ2s!#==?OfNO2O2fR!#==6T!y5&!#==$P!tD&!#==,R!#==3R!#==8Q!#==-Q!#==8KfJ!tQ/1SfK!#==5WfGfS!#==$WQ2!~J%UfG!#==OXfWfVfU!#=E;GfF!#==-!#48,I!#48%Y!#48&G!#489!sG$ffYO1fKfG!#481K!#48'YfI!#48-IQ1j!#@'$z!#48%LfOO3S3:!#48'IfKQ3:!#480J!#48+Y!#48+:f4O3O3fI!#48/z!#48+L!#481NO4!#451{!#45/!#CQ/1Q2!#JQ0!sD0}Q2!#Sp0!sD'!#4++IfNQ21fGO1fOf4!#4+:IfK!#4+'IQ26fJ!#4+0I!w3'!#4+1KO4S3;!#4+0I!wX&!#4+2!sR$<!#4+3Y!#4+$=!s\&!#4+1Y!#3^+!#e+'!sL3e!sL/;O!#4+&=!#4+%Y!#4+4I!#4+1!~W'F!s0'!#4+$I!#4+-IQ2H!xf%!zV$!#4+,IQ2J!s9$!#4+SQ!{X+J!{X&Z!{X'H!{X:!sG$ffZO1fL!#Ax&!{X+L!{X+ZfJ!{X/JQ1jfHO1Q33!{X&MfPO3S3>!{X+JfLQ3>!{X1K!{X,Z!{X,>f5!{X$J!{X/!t#&!{X$M!{X2OO4S3?!{[13!#o&0!sI$@!{^/35!{^0!sG$A!{a/36!{a0!sG$B!{d2JfOQ21fHO1fPf5!{d;JfL!{d+JQ26fK!{d1J!w?'!{d2LO4S3C!{d1J!wd&!{d3!sR$D!{d4Z!{d%E!s\&!{d2Z!{>,D!yF%e!sL4e!sL/CO!{d'E!{d&Z!{d5JQ2AQ1IQ2BQ2Cf1O!#mV,!{x+J!{x+J!{x/J!{x/JQ2H!y-%!zv$!{x-JQ2J!s9$!{xR!t&$K!yV%!#<v&ZfM!#:9%PfX!#<vAX!yj0MO4!#='?SfRO2O2fV!#='6XQ21!~l$2XO4fT!tQ&!#=',V!#='3V!#='8U!#='-U!#='8OfN!tQ/1SfO!#='5[fKfW!#='$[Q2ff[O1fYfK!#='O\f[fZfY!#=3;KfJ!#='-aQ1OfL!#4K%\!#4K&J!#4K9]!#4K$]O1fO!#9H&!#4K'O!#4K']fM!#4K-MQ1jfKO1Q3?!#4K%PfSO3S3F!#4K'MfOQ3F!#4K0N!#4K+]!#4K+Ff8O3O3!xk$1!#4K'?!#4K+P!#4K1R!#<}23@!y\0!#C9/1Q3A!#4E/!sD0}Q3B!#4B/R!#<}3MfRQ21fKO1fSf8!#4?:MfO!#4?'MQ26fN!#4?0M!w3'!#4?1OO4S3G!#4?0M!wX&!#4?2!sR$H!#4?3]!#4?$I!s\&!#4?1]!#3q+H!y{%e!sL4e!sL/GO!#4?&I!#4?%]!#4?4M!#4?/4!#4?7!~r'F!s0'!#4?$M!#4?-MQ2H!xz%b!t5$!#4?+MQ2J!s9$!#4?U!{L4^!{L%^O1fP!#90&!{L+P!{L+^fN!{L/NQ1j!#D:3PO4S3!#E-%fQfTO3S3K!{\+NfPQ3K!{\1O!{\,^!{\,Kf9!{\$N!{\0J!{\,Q!tG2SO4S3L!#rp<PO!#=60!sV$M!{o/!{l/!sT${!sT2!#5$,!#E{0!sT$~!sT2O!|72NfSQ21fLO1fTf9!|7;NfP!|7+NQ26fO!|71N!wv'!|72!w>$P!|71N!xC&!|73!sR$Q!|74^!|7%R!s\&!|72^!{i,Q!y_%e!sL4e!sL/PO!|7'R!|7&^!|75N!|705!|78N!|7+N!|7/N!|7/NQ2H!yU%b!t5$!|7,NQ2J!s9$!|7P!t$$K!y{%!#=N&^fQ!#:\%Pf\!#=NA\!z&0Q!#=NAWfVO2O2fZ!#=N6\Q21fM!#=N&X!tQ&!#=N,Z!#=N3Z!#=N8Y!#=N-Y!#=N8SfR!tQ/1S!#x0$!#=N1_fOf[!#=N$_Q2ff_O1f]fO!#=NO`f_f^f]!#=V;OfN!#=N-!#4b2`!#4b$`O1fRfN!#4b1S!#4b'afQ!#4b-QQ1jfOO1Q3L!#4R%TfWO3S3S!#4R'QfSQ3S!#4R0R!#4R+a!#4R+Sf<O3O3!xM$1!#4R'L!#4R+T!#4R1V!#=03M!y>0V!#=01N!#42/V!#=01O!#3z/V!#=03QfVQ21fOO1fWf<!#3w:QfS!#3w'QQ26fR!#3w0QQ1e!uk$!#3w1SO4S3T!#3w0QQ1f!sR+;!sR2U!#3w3a!#3w$V!s\&!#3w1a!#3Q+U!y]%e!sL4e!sL/TO!#3w&V!#3w%a!#3w4Q!#3w/8!#3w7!~T'F!s0'!#3w$Q!#3w-QQ2H!xz%b!t5$!#3w+QQ2J!s9$!#3wS!z}+T!z}+bfR!z}/RQ1j!#Cv3TO4S3W!{5&UfXO3S3X!{5+RfTQ3X!{51S!{5,b!{5,Xf=!{5$R!{50W!{5,U!tG2WO4S3Y!#<a<T!#<a1!sV$Z!{H/!{E/T!#<a1!sT$[!{X/!{U/T!#<a1!sT$\!{h2RfWQ21fPO1fXf=!{h;RfT!{h+RQ26!$-d+!{<%RQ1e!vF$!{h2!w>$]!{h1RQ1f!sR+;!sR2^!{h4!$8x$3_!s\&!{h2b!{B,^!y:%e!sL4e!sL/]O!{h'_!{h&b!{h5R!{h09!{h8R!{h+R!{h/R!{h/RQ2H!yU%b!t5$!{h,RQ2J!s9$!{hN!s~$K!yy%!#<_&bfU!#9m%Pf`!#<_A`!z$0U!#<_A[fZO2O2f^!#<_6`Q21!$Em$XO4f!yj%!#<_/^!#<_3^!#<_8]!#<_-]!#<_8WfV!tQ/1S!#n8$!#<_1cfSf_!#<_$cQ2ffcO1fafS!#<_Odfcfbfa!#<g;SfR!#<_-!#4;&!tm'hfefU!#4;-UQ1jfSO1Q3Y!#4'%Xf[O3S3`!#4''UfWQ3`!#4'0V!#4'+e!#4'+`f@O3O3!x$$!#4'+Y!#4'+X!#4'1Z!#<:3Z!xq0Z!#<:1[!#3c/Z!#<:1\!#3S/Z!#<:3UfZQ21fSO1f[f@!#3P:UfW!#3P'UQ26!#|T+!~|%UQ1e!uk$!#3P1WO4S3a!#3P0UQ1f!sR+;!sR2b!#3P3e!#3P$c!s\&!#3P1e!#3&+b!y8%e!sL4e!sL/aO!#3P&c!#3P%e!#3P4U!#3P/<!#3P7!~/'F!s0'!#3P$U!#3P-UQ2H!xz%b!t5$!#3P+UQ2J!s9$!#3PQ1hfffV!zk/VQ1j!#Bn3XO4S3d!z{&Yf\O3S3e!z{+VfXQ3e!z{1W!z{,f!z{,efA!z{$V!z{0d!z{,Y!tG2[O4S3f!#<$<X!#<$1!sV$gO!#<$9X!#<$1!sT$hO!#<$9X!#<$1!sT$i!{V2Vf[Q21fTO1f\fA!{V;VfX!{V+VQ26!#|5+!{&%VQ1e!vF$!{V2!w>$j!{V1VQ1f!sR+;!sR2k!{V4f!{V%l!s\&!{V2f!{0,k!y&%e!sL4e!sL/jO!{V'l!{V&f!{V5V!{V0=!{V8V!{V+V!{V/V!{V/VQ2H!yU%b!t5$!{V,VQ2J!s9$!{VL!s|$K!yw%!#;~&ffY!#94%Pfd!#;~Ad!y~0Y!#;~A_f^O2O2fb!#;~6dQ21!~D$2XO4f!#8D%!#;~-b!#;~3b!#;~8a!#;~-a!#;~8[f!#Dx,DQ1Sf[!#;~5gfWfc!#;~$gQ2ffgO1fefW!#;~Ohfgfffe!#<-;WfV!#;~-hfhfX!#4%-YQ1jfWO1Q3f!#3q%\f_O3S3m!#3q'Yf[Q3m!#3q0Z!#3q+i!#3q+mfDO3O3!wp$!#3q+f!#3q+\!#3q1^O4S3n!#;q1g!xd0^!#;q1h!#3T/^!#;q1i!#3D/^!#;q3Yf^Q21fWO1f_fD!#3A:Yf[!#3A'YQ26!#rd+!~m%YQ1e!un$!#3A1[O4S3o!#3A0YQ1f!sR+;!sR2p!#3A3i!#3A$q!s\&!#3A1i!~s,p!y'%e!sL4e!sL/!$R;%ZQ3q!#3A%i!#3A4Y!#3A/@!#3A7!}z'F!s0'!#3A$Y!#3A-YQ2H!x}%b!t5$!#3A+YQ2J!s9$!#3AO!z`%ZQ1j!#B?3\O4S3!$:7&]f`O3S3s!zp+Zf\Q3s!zp1[!zp,j!zp,sfE!zp$Z!zp0!$:7,]!tG2_O4S3t!#;c<\!#;c1!sV$uO!#;c9\!#;c1!sT$vO!#;c9\!#;c1!sT$w!{H2Zf_Q21fXO1f`fE!{H;Zf\!{H+ZQ26f[!{H1!y^$j!{H5!w>$x!{H1!zX$j!{H5!sR$y!{H4j!{H%z!s\&!{H2j!zz,y!xv%e!sL4e!sL/xO!{H'z!{H&j!{H5Z!{H0A!{H8Z!{H+Z!{H/Z!{H/ZQ2H!yU%b!t5$!{H,ZQ2J!s9$!{HJ!sz$K!yu%!#;a&jf]!#8o%Pfh!#;aAh!y|0]!#;aAcfbO2O2ff!#;a6hQ21!$1J$XO4fdO!#;a3f!#;a3f!#;a8e!#;a-e!#;a8_f^O!#;a0_!#;a5kf[fg!#;a$kQ2ffkO1fif[!#;aOlfkfjfi!#;i;[fZ!#;a-iQ1Of\Q1j!xn$3n!#3c%_fbO3!#3`']f_!s>&`fcO3S3{!#3l0^!#3l+m!#3l+{fHO3O3!wm$!#3l+t!#3l+`!#3l1b!#PN3u!x^0b!#;[1v!#3L/b!#;[1w!#3</b!#;[3]fbQ21f[O1fcfH!#39:]f_!#39']Q26!#po+!~e%]Q1e!uk$!#391_O4S3|!#390]Q1f!sR+;!sR2}!#393m!#39$~!s\&!#391m!~k,}!x}%e!sL4e!sL/|O!#39&~!#39%m!#394]!#39/D!#397!}t'F!s0'!#39$]!#39-]Q2H!xz%b!t5$!#39+]Q2J!s9$!#39M1of^f`!zA&afdO3S40!zA1_!zA,n!zA+40fI!zA$^!zA/!z1/`O4!zN,a!zN2cO4S41!#;<<`!#;<1!sV$2O!#;<9`!#;<1!sT$!t&-!#;<0`!#;<1!sT$!{%3^fcQ21f\O1fdfI!{%;^f`!{%+^Q26f_!{%1^Q1e!vS$!{%2`O4S45!{%1^Q1f!sR+;!sR26!{%4n!{%$47!s\&!{%2n!z[+46!xY%e!sL4e!sL/5!sL%ZQ47!{%&n!{%5^!{%0E!{%8^!{%+^!{%/^!{%/^Q2H!yb%b!t5$!{%,^Q2J!s9$!{%H!sx$K!ys%!#;:&nfa!#8H%Pfl!#;:Al!yz0a!#;:AgffO2O2fj!#;:6lQ21!$/_$XO4f!#W5%!#;:-j!#;:3j!#;:8i!#;:-i!#;:8cfbO!#;:0c!#;:5of_fk!#;:$oQ2ffoO1fmf_!#;:Opfofnfm!#;B;_f^!#;:-of`fb!#3T%cf!#[:+!#3Q%b!#3Q+q!#3Q'!sT%dfgO3fLO3O3!wP$!#3Z'41!#3M+d!#3M1f!#:u242!xA0!#@,/1Q43!#3,/!sD0}Q4!~u1f!#:u3affQ21f_O1fgfL!~r;afc!~r+aQ26!#o'+!~F%aQ1e!ut$!~r2cO4S48!~r1aQ1f!sR+;!sR29!~r4q!~r%:!s\&!~r2q!~L,9!x`%e!sL4e!sL/!$[6%ZQ4:!~r&q!~r5a!~r0H!~r8!}W'F!s0'!~r%a!~r/aQ2H!y'%b!t5$!~r,aQ2J!s9$!~rL!z,'c!z,,r!z,2efhO3fM!z,$b!#:a:d!#:a-e!z:2gO4S4;!#:a<d!#:a1!sV$<!#:a:d!#:a1!sT$=!#:a:d!#:a1!sT$>!zm2bfgQ21f`O1fhfM!zm;bfd!zm+bQ26fc!zm1bQ1e!v\$!zm2dO4S4?!zm1bQ1f!sR+;!sR2@!zm4r!zm%A!s\&!zm2r!zG,@!xG%e!sL4e!sL/?O!zm'A!zm&r!zm5b!zm0I!zm8b!zm+b!zm/b!zm/bQ2H!yk%b!t5$!zm,bQ2J!s9$!zmF!sv$K!yq%!#:_&rfe!#:_'p!#:_Ap!yx0e!#:_AkfjO2O2fn!#:_6pQ21!$,6$XO4fl!#:_4n!#:_3n!#:_8m!#:_-m!#:_8gff!#:_1g!#:_5sfcfo!#:_$sQ2ffsO1fqfc!#:_Otfsfrfq!#:g;cfb!#:_-!#3@%e!#3@+t!#3@1gfjO3fOO3O3!}>%!#:G';!#33+h!#331jO4S4B!#:J1<!x+0j!#:J1=!~n0j!#:J1>!~^0j!#:J3efjQ21fcO1fkfP!~[;efg!~[+eQ26!#mM+!~/%eQ1efu!~[5gO4S4!$XH1eQ1f!sR+;!sR2!$XH4u!~[%E!s\&!~[2u!~5,!$XH'!sL3e!sL/!$XH'4!$XH&u!~[5e!~[0L!~[8!}B'F!s0'!~[%e!~[/eQ2H!tK$1b!t5$!~[,eQ2J!s9$!~[J!#9j4h!#9j-i!y]2k!#@~2!yW/h!#9g1kO4S4F!#9g:h!#9g1!sT$G!#9g:h!#9g1!sT$H!z22ffkQ21fdO1flfQ!z2;ffh!z2+fQ26fg!z21fQ1efv!z25hO4S4I!z21fQ1f!sR+;!sR2J!z24v!z2%K!s\&!z22v!yd,J!wf%e!sL4e!sL/IO!z2'K!z2&v!z25f!z20M!z28f!z2+f!z2/f!z2/fQ2H!tK$1b!t5$!z2,fQ2J!s9$!z2D!st$K!yl%!#9e&vfi!#9e't!#9eAt!yv0i!#9eAofnO2O2fr!#9e6tQ21!$&a$XO4fp!#9e4r!#9e3r!#9e8q!#9e-q!#9e8kfj!#9e1k!#9e5wfgfs!#9e$wQ2ffwO1fufg!#9eOxfwfvfu!#9m;gff!#9e-!#9/$B!~P,k!~P2m!#LP3F!wK0nO4S4L!#9//G!~60n!#9/1H!}~0n!#9/3ifnQ21fgO1fofT!}{;ifk!}{+iQ26!#jq+!}O%iQ1efy!}{5kO4S4M!}{1iQ1f!sR+;!sR2N!}{4y!}{%O!s\&!}{2y!}U,N!wm%e!sL4e!sL/MO!}{'O!}{&y!}{5i!}{0P!}{8!|d'F!s0'!}{%i!}{/iQ2H!tK$1b!t5$!}{,iQ2J!s9$!}{H!#8K4l!#8K1o!#?40!y$/l!#8H1oO4S4P!#8H:l!#8H1!sT$Q!yK2jfoQ21fhO1fpfU!yK;jfl!yK+jQ26fk!yK1jQ1efz!yK5lO4S4R!yK1jQ1f!sR+;!sR2S!yK4z!yK%T!s\&!yK2z!x},S!w%%e!sL4e!sL/RO!yK'T!yK&z!yK5j!yK0Q!yK8j!yK+j!yK/j!yK/jQ2H!tK$1b!t5$!yK,jQ2J!s9$!yKB!sr$K!#g[$!#8F&zfm!#8F'x!#8FA!z%1m!#8FAsfrO2O2fv!#8F6xQ21!$#6$XO4ft!#8F4v!#8F3v!#8F8u!#8F-u!#8F8ofn!#8F1o!#8F5{fkfw!#8F${Q2ff{O1fyfk!#8FO|f{fzfy!#8N;kfj!#8F1xQ4!%an0qO4S4U!#7q/P!}_0rO4S4V!#7t/Q!}R0r!#7t3mfrQ21fkO1fsfX!}O;mfo!}O+mQ26!#gQ+!|{%mQ1ef}!}O5!~j$W!}O1mQ1f!sR+;!sR2X!}O4}!}O%Y!s\&!}O2}!}%,X!wC%e!sL4e!sL/WO!}O'Y!}O&}!}O5m!}O0T!}O8!|:'F!s0'!}O%m!}O/mQ2H!tK$1b!t5$!}O,mQ2J!s9$!}OF!#7G4p!#7G1s!#=Y0!x`/p!#7D1sO4S4Z!xs2nfsQ21flO1ftfY!xs;nfp!xs+nQ26fo!xs1nQ1ef~!xs5pO4S4[!xs1nQ1f!sR+;!sR2\!xs4~!xs%]!s\&!xs2~!xM,\!vS%e!sL4e!sL/[O!xs']!xs&~!xs5n!xs0U!xs8n!xs+n!xs/n!xs/nQ2H!tK$1b!t5$!xs,nQ2J!s9$3!xqC2K!#d$$!#7B&~fq!#7B'|!#7BA|Q4U!#75?wfvO2O2fz!#756|Q21!#zh$XO4fx!#754z!#753z!#758y!#75-y!#758sfr!#751s!#754p+01@fof{O4Q2e!s4$Q2f!s-$O1f}fo!#7>Np+01A!sx%~f}!#7L;ofn!#7D11Q4V!};0u!#Gn1Z!}-0vO4S4^!}-2qfvQ21foO1fwf\!}-;qfs!}-+qQ26!#ck+!|Z%qQ1!u|$B!}15!~L$_!}11qQ1f!sU/;!sU2`!}43!sS&O1S4a!sb,!}:1!sw+!|o%`!w7%e!sR7e!sR2!y@&ZQ4a!}C%!t>+O!}F0q!}F0X!}F8!|3'F!s0'!}F%q!}F/qQ2H!tQ'1b!t;'!}L,qQ2J!s<'!}OD!#6o4t!#6o1w!#<a3rfwQ21fpO1fxf]!xd;rft!xd+rQ26fs!xd1r!vh&C!xd5tO4S4b!xd1r!wk&C!xd5!sU$c!xd7C!xd%d!sb,!xd5C!x8,c!xd-C!xd7!sR-b!xd+d!xd,C!xd5r!xd0Y!xd8r!xd+r!xd/r!xd/r!xd&C!xd+C!xd0r!xd&C!xdA!sw$K!#`i$!#73%!s\$f!$Ag%2Pp+01A!#79@!sI%!#C`-u!#GXA{fzO2O2f~!#7I5!t?&1!#w?$XO4f|!#7L4~!#7L3~!#7L8}!#7L-}!#7L8wfv!#7L1w!#7L8Dfsp+01@!#7O'D!#7O%D!u{%Bfs!#7RRE!se$!w:$!sh$p!#7f@sfr!#7^1}Q4^!}W0y!}W4ufzQ21fsO1f{f`!}W;ufw!}W+uQ26!#aA+!}$%u!{[&F!}W5wO4S4e!}W1u!|^&F!}W5!sU$f!}W7F!}W%g!sb,!}W5F!}',fO!}W,F!}W7!sR-eO!}W'g!}W,F!}W5u!}W0\!}W8!|='F!s0'!}W%u!}W/u!}W&F!}W+F!}W0u!}W&F!}WD!x7,vf{Q21ftO1f|fa!x7;vfx!x7+vQ26fw!x71v!v;&G!x75xO4S4h!x71v!w>&G!x75!sU$i!x77G!x7%j!sb,!x75G!wc,i!x7-G!x77!sR-h!x7+j!x7,G!x75v!x70]!x78v!x7+v!x7/v!x7/v!x7&G!x7+G!x70v!x7&G!x7?!su$K!#^H$!#6f,Gfy!#6f-E!#6fDE!#6f/y!#6f@p!#3N$O2O2p+01C!#6l9EQ21!#sa$XO4p+01A!#6o3!se$!#6r2p!#;I&!#6u3p+01B!#6x,!s6%!#6{7{fz!#6{1{!#6{8Hfwp+01D!#6{'H!#6{%H!v8%Ffw!#6{RI!se$p+01G!sh$p!#77Lwfv!#7/+!}X,xf}Q21fvO1f~fc!}X;yf{!}X+yQ26!#_b+!}%%y!{\&J!}X5{O4S4k!}X1y!|_&J!}X5!sU$l!}X7J!}X%m!sb,!}X5J!}+,lO!}X,J!}X7!sR-!$jr%ZQ4m!}X,J!}X5y!}X0`!}X8!|@'F!s0'!}X%y!}X/y!}X&J!}X+J!}X0y!}X&J!}XD!wp4zf|!wp+zQ26f{!wp1z!ut&K!wp5|O4S4!&5X1z!vw&K!wp5!sU$o!wp7K!wp%p!sb,!wp5K!wD,o!wp-K!wp7!sR-!&5j'4p!wp,K!wp5z!wp0a!wp8z!wp+z!wp/z!wp/z!wp&K!wp+K!wp0z!wp&K!wp=!ss$K!#\t$!#6H,Kf}!#6H-I!#6HDI!#6H/}!#6HD!~s%O!#6K%G!#6K9IQ21!#p}$!#6K%E!#6K7G!#6K6G!#6K;F!#6K1F!#6K7p!#8>%!#6N/!s;$!#6Q8Lf{p+01H!#6Q'L!#6Q%L!vA%Jf{!#6QRM!se$p+01K!sh$p!#6eX{fz!#Ff,!}N5|f~!}N+}Q26!#^^+!|w%}!{R&N!}N4!t2$O4S4q!}Q1}!|X&N!}Q4!sX+r!}T7N!}T%s!se,!}T5N!}$,rO!}T,N!}T7!sR-qO!}T's!}T,N!}T5}!}T0d!}T8!|>'F!s0'!}T%}!}T/}!}T&N!}T+N!}T0}!}T&N!}TB5f~Q26!vU%!w\0~!uZ&O!w\8AO4S4t!w\1~!v`&O!w\8!sX$u!w\7O!w\%v!se,!w\5O!w0,u!w\-O!w\7!sR-t!w\+v!w\,O!w\5~!w\0e!w\8~!w\+~!w\/~!w\/~!w\&O!w\+O!w\0~!w\&O!w\;!sq$!}D$B!#631!s'$B!#66-M!#66D!%Jr/!sg%!#69C!#Gg%!#69%K!#699MQ21!#oB$!#69%I!#697K!#696K!#69;J!#691J!#69;!#8/%!#6<3D!#6<8!vO$@p+01L!#6?'P!#6?%P!vJ%N!sI$!#6BRQ!t++O!sk+!#6V^@f~!#6K-5p!#YX$!}X$B!}X0!s8$!{Y&R!}[8DO4S4w!}[0!s[&f!s[/;!s[5x!}^7R!}^%y!se,!}^5R!}2,!$sq%e!sR7e!sR2!&Fj%ZQ4y!}^,R!}^4!u4%!}a/h!}a7p!|M-F!s3-!}g$!s6%!}j,!sz&H!t`'!}m%R!}m/!sI&J!s?'!}p=!w%'C!uY&S!w^8EO4S4z!w^4C!vb&S!w^8!s[${!w^7!&T&$4|!se,!w^5!&Sb+4{!w^-S!w^7!sR-z!w^+|!w^,S!w^8C!w^0i!w^;C!w^/C!w^2C!w^2C!w^&S!w^+S!w^3C!w^&!&Th9!su$!}<$F!#6N1S!s;%!#6N,Q!#6NDQ!#6N2F!#6ND!~g%O!#6N%O!#6N9QQ2!#bu$!#6Q,M!#6Q7O!#6Q6O!#6Q;N!#6Q1N!#6Q;!#8G%!#6Q3H!#6Q8Tp!#4l&P!#6Q'T!#6Q%T!vM%R!sI$!#6QRU!t++S!sk+!#6e^!#8y%!#6T,!}$'E!{X&U!}]8GO4!}Z4F!|^&V!}Z8HO4S4}!}Z7!&G|$4~!se,!}Z5!&G\+4!$w@&!sR7e!sR1!u'2H!w4%!}j$~!}j,V!}j8F!}j0l!}j;F!}j/F!}j2F!}j2F!}j&V!}j+V!}j3F!}j&V!}j>!w7'G!v;&W!w78IO4S50!w77!&C>$51!se,!w75!&Bv+50!w7-W!w77W!w7;I!w7,51!w7,W!w78G!w70m!w7;G!w7/G!w72G!w72G!w7&W!w7+W!w73G!w7&!&D47Q!#5y'J!#5y1W!s;%!#5y,U!#5yDU!#5y2J!#5yD!~7%O!#5y%S!#5y9U!#5y%F!#5y,Q!#5y7S!#5y6S!#5y;R!#5y1R!#5y;!#7r%!#5y3L!#5y8Xp!#4<&T!#5y'X!#5y%X!vM%Vp!}k,!w`5!#5y:Y!t++W!sk+!#65^!#8I%!#5y5I!|:&Y!}68K!#5y+!}3/!&7_$52!sb&Z!}37!&7?+!sz2L!|_'e!sb7e!sb29!sb9ZQ52!}C,Z!}C8!&890p!}C;J!}C/J!}C2J!}C2J!}C&Z!}C+Z!}C3J!}C&Z!}C;!vh/[!vh%3!vS&[!vh7[!vh;M!vh0[!vh7[!vh;M!vh-3!vh,[!vh8K!vh0q!vh;K!vh/K!vh2K!vh2K!vh&[!vh+[!vh3K!vh&[!vh5Q!#5''N!#5'1[!s;%!#5',Y!#5'DY!#5'2N!#5'D!}A%O!#5'%W!#5'9Y!#5'%J!#5',U!#5'7W!#5'6W!#5';V!#5'1V!#5';!#6|%!#5'3P!#5'8!tF$Lp+01X!#5''\!#5'%\!vM%!t~$L!#5'R]!t++[!sk+!#5?^!#7S%!$&a,!|g-]O1O!#>[&]!|d7^!|d;P!|d0^!|d7^!|d;!sb+Z!tX,^!tX%S!s5/O!|p3!&/C0t!|p;N!|p/N!|p2N!|p2N!|p&^!|p+^!|p3N!|p&^!|p9!vN/_!vN;Q!vN0_!vN7_!vN;Q!vN6_!vN1_!vN8O!vN0u!vN;O!vN/O!vN2O!vN2O!vN&_!vN+_!vN3O!vN&_!vN3Q!#4>'R!#4>1_!s;%!#4>,]!#4>D]!#4>2R!#4>D!|T%O!#4>%[!#4>9]!#4>%N!#4>,Y!#4>7[!#4>6[!#4>;Z!#4>1Z!#4>;!#67%!#4>3T!#4>8`p!~Y'\!#4>'`!#4>%`!vM%^p!}2,!s$3!#4><a!t++_!sk+!#4R^!#6f%!#4>0!|M'a!|M;S!|M0a!|M7b!|M;T!|M6b!|M1b!|M8!%~W0x!|M;R!|M/R!|M2R!|M2R!|M&b!|M+b!|M3R!|M&b!|M7!uh/c!uh;U!uh6c!uh1c!uh8S!uh0y!uh;S!uh/S!uh2S!uh2S!uh&c!uh+c!uh3S!uh&c!uh1Q!#35'V!#351!s\$V!#35-a!#35Da!#352V!#35D!~,&!#35%_!#359a!#35%R!#35,]!#357_!#356_!#35;^!#351^!#35;!#5-%!#353X!#358dp!}P'`!#35'd!#35%d!vM%!wq$T!#35Re!t++c!sk+!#3I^!#5]%!#353!t6$e!{g;W!{g6e!{g1e!{g8!%u$0|!{g;V!{g/V!{g2V!{g2V!{g&f!{g+f!{g3V!{g&f!{g6!ti'W!ti0}!ti;W!ti/W!ti2W!ti2W!ti&g!ti+g!ti3W!ti&g!ti/Q!}P+Z!}P2g!s;%!}P-e!}PEe!}P3Z!}PE!yf%O!}P&c!}P:e!}P&V!}P-a!}P8c!}P7c!}P<b!}P2b!}P<!#3I%!}P4\!}P9hp!{k'd!}P+h!}P&h!vM%!#Y0%!}PRi!t++g!sk+!}d_!#3x%!#X|,!zh'!%r:/p!$1C%!zk8Z!zk/Z!zk2Z!zk2Z!zk&j!zk+j!zk3Z!zk&j!zk4!t=$[!t=/[!t=2[!t=2[!t=&k!t=+k!t=3[!t=&k!t=,Q!|$+^!|$2k!s;%!|$-i!|$Ei!|$3^!|$E!x>%!|$'g!|$:i!|$&Z!|$-e!|$8g!|$7g!|$<f!|$2f!|$<!}y&!|$4`!|$9lp!zC'h!|$+l!|$&l!vM%j!sI$!|$Sm!t++k!sk+!|<_!~P&!|$-!z<$]!z</^!z<2^!z<2^!z<&n!z<+n!z<3^!z<&n!z<2!t-$_!t-2_!t-2_!t-&o!t-+o!t-3_!t-&o!t-'!{B,b!{B2o!s;%!{B-m!{BEm!{B3b!{BE!wX%!{B'k!{B:m!{B&^!{B-i!{B8k!{B7k!{B<j!{B2j!{B<!};&!{B4d!{B820p!y]'l!{B'20!{B%20!vM%n!sI$!{BR!u~$!t+%o!sk+!{V_!}j&!{B-!ue$a!z,2b!z,2b!z,%22!z,'22!z,3b!z,%!s?$!z,+!sw+c!sw2c!sw&3!sw+3!sw3c!sw&3!we,!z|%f!z|123!s;%!z|,21!z|D21!z|3f!z|E!w:%!z|'o!z|921!z|&b!z|-m!z|8o!z|7o!z|<n!z|2n!z|<!|u&!z|4h!z|9!tq$d!zj%!z|'4!z|&4!vM%!uh$d!z|S5!t+'!wj$!sk$!{8`!}L&!#Jl,!yv'e!yv2f!yv&6!yv+6!yv3f!yv&6!yv-!se'g!se&7!se+7!se3g!se&!wF$!z[,j!z[27!s;%!z[-5!z[E5!z[3j!z[D!vq&!z[&23!z[:5!z[&f!z[,21!z[723!z[6!}e$!z[822!z[122!z[<!|T&!z[4l!z[98p!xv&24!z[+8!z[&8!vM%6!sI$!z[S9!t+'!wj$!sk$!zo`!}'&!#6Y,!yd'i!yd&9!yd+9!yd3j!yd&:!yd1m!yd2:p!#3S,!yd$8!ydE8!yd3m!ydE!uu%!yd'6!yd:8!yd&i!yd-4!yd86!yd76!yd<5!yd25!yd<!wZ%!yd5o!yd9;!wz'27!yd+;!yd&;!vM%9p!#@%%!yd8!w`'n!w`2;!tV-!w`%9!w`E9!w`3n!w`E!z\%!w`'7!w`:9!w`&j!w`-5!w`87!w`77!w`<6!w`26!w`;!#4?&!w`320!w`9<p!|a&28!w`+<!w`&<!vM%!{d$l!w`7!~D==!t&'!wh$!si$!~X`!#4l%Ef0!xw%!uE$!xw/>p!#6Q,!xw$<!xwE<!xw221!xwE!u2%!xw':!xw:<!xw&m!xw-8!xw8:!xw7:!xw<9!xw29!xw<!#3R%!xw43!xw9?!w7'2;!xw+?!xw&?!vM%=!yq%!xw8!wQ-?!tG-!wQ%=!wQE=!wQ32!wQE!yb%!wQ';!wQ:=!wQ&n!wQ-9!wQ8;!wQ7;!wQ<:!wQ2:!wQ<!#3C%!wQ44!wQ9@p!{g&2<!wQ+!%=A%2@!vM%!{U$0!wQ5!}H=A!t$+?!sg+!}\_!#3n%!}H$!xh'!t2$4!xh/@!xhE@!xh35!xhE!t}%!xh'>!xh:@!xh%21!xh-<!xh8>!xh7>!xh<=!xh2=!xh<!#34%!xh47!xh9Cp!w&'?!xh+C!xh&C!vM%!w&$3!xh7!w:'!%6DD2A!w:36!w:E!y>%!w:'?!w::A!w:&2!w:-=!w:8?!w:7?!w:<>!w:2>!w:<!~u&!w:48!w:9!st$!tv$!%6n'2!%6n%2!%6n$2B!sI$!w:3!|z=E!s~+C!se+!}6_!#3F%!|z$!xQ$C!xQED!xQ39!xQE!th%!xQ'B!xQ:D!xQ&5!xQ-@!xQ8B!xQ7B!xQ<A!xQ2A!xQ<!~^&!xQ4;!xQ9Gp!vm'C!xQ+G!xQ&G!vM%!wy$7!xQ5!w$>E!w$3:!w$E!xo%!w$'!%0792E!w$&6!w$-!%0:72!%0:62!%0:;2!%0:12B!w$<!~L&!w$4<!w$9Hp!zt'!%0F'2!%0F%2!%0F$2!}R%!w$1!|Q=I!s|+G!sc+!|e_!~s&E!%@\%!x?8G!x?3<!x?E!tS%!x?'E!x?:H!x?&9!x?-D!x?8F!x?7F!x?<E!x?2E!x?<!~:&!x?4?!x?9Kp!v]'G!x?+K!x?&K!vM%!wi$;!x?3!ur4I!ur&:!ur-!%$z72!%$z62!%$z;2!%$z12!%$z;!}+'!ur4!%$}82Lp!yV'!%%$'2!%%$%2!%%$$!#V4$<!ur/!{1=M!sz+K!sa+!{E_!}Q&!{1'!w1-K!w1&<!w1-G!w18J!w17J!w1<I!w12I!w1<!u1%!w15C!w19!#JO+K!w1+O!w1&O!w1%!v]$!+Jo/!uF6!$x:62!$x:;2!$x:12!$x:;!wV&!uF5!$x:8!#Fs%p!y?$!uF'!$x:%2!$x:$2N!sI$!uF,!yO=Q!sx+O!s_+!yc_!{m&Ef0!v]3M!v]7M!v]<M!v]2M!v]<!t_%!v]5G!v]9S!u#+O!v]+S!v]&S!v]%!v3$!+9M,!tj3!$n212!$n2;!vP&!tj5!$n282Tp!vp'!$n2'2!$n2%2!$n2$2R!sI$!tj'!xG=U!sv+S!s]+!x[_!zc&!xG/!st$!v%2P!v%<!t,%!v%5K!v%9W!tM+S!v%+W!v%&W!v%%!uY$!+#}'!t;0!uG%!t;5!$cO82Xp!ug'!$cO'2!$cO%2!$cO$2V!sI$!t;%!w<=Y!st+W!s[+!wP_!yV&Ef0!uR,!sS%!uR5O!uR9[!sx+W!uR+[!uR&[!uR%!u+$!'ma%!s|3!$Xt8!}t%!t{$!$Xt'2!$Xt%2!$Xt$!~T%LO4!vN?]!sr+[!sY+!vb_!xf&!#:V+!u;%R!u;9_!sc+[!u;+_!u;&_!u;%!to$O!u;%!sb0`!tL+!$NU'2!$NU%2!$NU$2^p!~#&!uu<a!sp+_!sW+!v1_!v+%!}[%!ty,b!sF+^!ty+c!ty&c!ty%!tW$S!#=d$NQ!+vN%p+02d!y$-g01QGS54!#oP%eO1Q1\!#7y'_!+bC$QgS55!se$O1!#p'%!'Au1!s;+g01RmS56O2!sx,!sO/!s;+g01TBS57O2!#pZ%!sO/!s8+g01UVS58Q1!+bR$7!$h&$9Q!+ct-2M!sB/:O1S5;O1S5!+vF$5=O2S5>O2!||%!$E#$!u_%q!tF'3!#<CD!vx$!w,$dp+02!wK,!x^Z!xY%!{<-!wJ+g!wJ5Q!wE3h!wE7hO1Q!w@-h!w@7!sJ$!w;,h!w;4!sG$!vL3h!vL+h!vL1!tk8i!tk7i!tk1i!tk7i!tk1i!tk4i!tk7i!tk+!'2^,!x7=j!sP$!uB$p+02gp!xKb!xF%!x7%!v&5k!v&7l!v&1l!v&7l!v&1l!v&4l!v&7l!v&+l!v&/!tM1m!tM1m!tM7m!tM1m!tM4m!tM7m!tM+!&zT'!wO=n!sN$!tz$p+02kp!wcb!w^%!wO'!ud+o!ud1o!ud630!ud030!ud3!sG%!ud2!s;$!ud$!sW$3!w11!t#%1!t#11!t#41!t#71!t#+1!#BS&!vc:32!sL$!tR$!uT$p!vwb!vr%!vc-!u>%3!u>13!u>44!u>74!u>+4!#Dk,!sY'5!sY75!sY+5O1O3!uo=6!sJ$!t&$!t`$!v'c!u~%!uo'!tp%7!tp78!tp+8O1O3g01V3!~R'1R!#:G&!s%d!#:|-!#;01!sA;!s%,!'zj$5?O1!s$3S5@!s;5!s$SS5A!#5?+O2S5Bg01W<!u|-!#5]+!v-~!v-$2MQ!uI7S5CO1!s$QS5DO2S5Eg01XE!#EA&c!u70!vp,S5FO3!&gz'p+03<O!&g}/!z?'32O3p+02W!&UL$!+bZ$g01Y^S5G!sd,=!sd4!{&$33O3S5Hp+02XO3S5I!z}$g01Z<S5J!#J^+j!sm,O3!s=/5IO3Q!t7%!sm&!sh+VS5K!sQ0H!sa0!tB&!sc%!t^,!sR&K!sP130!sb333!un%bO3O5!s&'!sI-f0O3S5LeQ5Lg01[0S5M!#Ew'of1p!}q'!}g$9f0O7g01\SS5N!sM$Q1[!sD$O1!#J,%k!up%_g01]jS5OQ2X!sJ&!#<%+!#BF'!s>'!#BF32X!su&!#=&2!sX,!sE,S5P!{m/Q2Y!{a$P!{Z4XO1S5QO1S5RO1S5!%L'$5TO2!#37Y2]O1S5UO1S5VO1S5WO1S5X!{@?Y!v&/!#FkC3@p+03?p+03>!yl$!{F$p+03;p+03:p+039p+038p+037p!#75B!#70%OEf0Q!w`/n!w`:o!w`?o!w`7o!w`+!sE$S5Z!w`7ZQ!w;'!v/+o!v/1!tY3!#=z$!tY:!#>f/!tY'!sX%!sE,S5[!tY7[!tY4!sU%!w`CDp+03Cp+03Bp+03Ap!wtb!wo%!#KM1!t]$2!up?3!up73!up+!sE$S5\!up7\!up53!up/!t714!t774!t7+!sE$S5]!t77]!t754!t7'!w#=Hp+03Gp+03Fp+03Ep!w;b!w6%!#?>'!uN'6!uN77!uN+7!uN%^!uN7^!uN57!uN,!sx18!sx+8!sx%_!sx7_!sx5!sU$!vF?Lp+03Kp+03Jp+03Ip!vZb!vU%!#EO-!tV$:!u7+:!u$$!u45!sQ+;!sQ+;!sQ%!uJ3!s=$O2g01^FS5`!#@0'_Q5BQ5EO2S5ag01_TS5b!$%g$3!%h>%5Og01`;S5c!s;$!|$&S5dg01`YS5eQ1CQ1DQ2PQ5c!sT%a>S5f!si%!s\+g01a^S5g!|v$!s;'O2Q2QQ1\Q!s>%!t#%hO<fyO4Q!t0$b8S5ip+03NO1!y[&!sd%NO1!uE$b[S5jQ59Q!#X:$k!#6c%59O2S5l!sY'=!u?$!s1$>O2!$K~$!s+%S5m!sK'!sY$ng01cCS5og01c_S5p!t&%f1O3pB0000i222HapB0122S5qQ5nQ5o!si'!t'/!sF$rg01dCS5s!wN&A!#3`&!{w&!s;'!s8,!uz$t!sw'!#4@&C!s^&!u31Q5s!#Kk%U!s~2!s;'O2Q!ss0!s>$W!x3+u!sv1g01e4S5v!sN&V!sN&g01eUS5w!#DG&\Q!#Bp$xO1S5y!s<'!t%,Zg01enS5zQ1\g01fKS5{!tI2O2Q5uO2O3!tG+fhS5|!sL2!#;x&!tz$}!#5v+!u@+X!u@+~!sT%5~!vE0g01gOS60!sU2Q5O!u<&2S6!{l%!s7$!s~+Y!s~'6!~g$RQ62!sT$!s~-h6S63!sU2Q5x!#9A&!ug'ZO!#9A,!sc,\S64!sH3!sc,!sA'[!xD+!s5'!sj-iBS65g01i^S66!sW2S67eQ67Q5v!yV&I!t3+!wv+!s>$J!wv$Q!wq$!u'$!s<,!wl&4!s:2S68!w~,Q5|!sE2Q!wn3!sD$K!sc+9O2S6:Q5OQ69!wq0Q60!sS2Q!wa3!sD$L!sq+;!wa&;!wa0Q63!sP2!w\1!sA$M!w\5Q64!sC3!wW0!sA$N!tK+<!s8,!sh,5Q66!sP4=eQ6=p-0!w;$!s%;Ig01jjS6>g01kVS6?g01lBS6@!#hv$lkS6A!s1%mTS6BQ!s%7g01n3S6!&Rh$6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO2S6KQ!t-$Q!t%$Q6DO2S6L!s4'CO2S6MO3O3g01nRS6NO2Q1IQ6>Q6?!s_'!sh2EO2S6O!s4'BQ!tZ$2S6PO3O3Q!sh%MQ6>O1!#Ox&6>O1g01o>S6Q!s[$!s+3g01o\S6RQ1Df4O2S6Sf9g020:S6TQ1DO1O4f9!sW'!sL$8O2S6Uf9Q!sG+O4f2!t$1!sO$6O2S6V!sO/!s[1S6Wf1!t`5!sd&5O2S6Xf9!s5&!{>$Y!si1S6Z!tj,!sa-7O2S6[!sP1\!sp+3O2S6]O4O4O4g020XS6^!sM$g0216S6_g021ZS6`!s;'2ES6ag022dS6bQ6bg023DS6cQ6_Q!sL&Q6aQ!sB$Q6cg023dS6d!sB:4HS6e!sB;lS6f!w[$25WS6!#=K+6hg026:S6iQ!s<%!#6Y$j!u8$6aS6kO7O6S6lg027AS6mQ6bO1Q!t79Q!t2'7cS6n!t2$6Q16Q5:O1S6oO1S6pO2S6qQ6ig028FS6!#r,$28iS6s!w-$hQ!s`%2MQ2`!zC%tO3S6u!s>,19O1S6vO2S6wO3O4Q!ts$8S6xQ!tn+!v_;9LS6y!u29!uI>!v:&5AO2S6zg02:0S6{Q!uZ+2MQ18O1S6|O1S6}O2S6~!tf&S70g02:WS71!t-7f;O6S72O7!u1E;;S73!u1Vr!s+$!ty%:O2S74!vi'^O2S75O3S76Q6{!u['TO2S77!u5&!v5HYO2S78Q6{Q74!um+9O7S7:!uMB!t,Bjg02;_S7;!t#/<!sza!v,-2MQ!wx$7=O2S7>Q77O3!v#$q!t;+?!t;a~!v3$>!su+@!suawQ6iQ6j!su+A!sua!y&%7O2S7B!tw$6!t$+C!w'f74Q6hO3S7DQ!|;/1!#P6$7E!t;+F!t;+!{GW!u2&!zp'S7G!sVB!zh%!tM,HO7O8!s$3g02<F!sl,cO2S7Ig02<hf0f2Q5gg02=ZS7Jg02>:S7KO2Q1rQ!s6%Zf0f2O2Q7KO3dg02?F!z,$Xf1O3O4S7Li234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!,7]$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?4__p!tL%?!#AGA5xg02?eS7M!#Ne%7N!#Bj$f8!#F-'f9O2f5!#Ec+S7O!#EQ%5Af6O2S7Pf:O2S7Q!#S5'f5f4O2S7R!#S$,f5O2S7S!#K4&!s`%T!sV&:!#4w%Uf!#ED$f:f;O2S7V!t\&!$bo$S7WQ1Rf7!sX$f9O2S7X!t,%1Zf;!#;i$7Yf9!#Tg&f9!s}&Z!tQ&:!#O@2!s+P126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0Q5E!#Kr+c!#F2&7[!s8-2H!s0'!#o@+!#Kh'!sY,\!#Fw%PO!#W1&!$B[$3Op+03Nf<fCfDfQfcfgfkp!#Xl&FOCi2@7__arith!ze$@!vB%p!#V>$!wm+!#G{$2O2ei2A3H10!sS$Ai2B2H9!s2$Bi2C2H8!s2$Ci2D2H7!s2$Di2E2H6!s2$Ei2F2H5!s2$Fi2G2H4!s2$Gi2H2H3!s2$Hi2I2H2!s2$Ii2J2H1!s2$Ji2K2H!tF%Ki2L1H!s1$Li2M7__sat4!tJ%Mi2N!s7&!tg%Ni2O!s7%5!sd%Oi2P!s7&!t%%Pi2Q4cstr!s4$Qi2R4SLT!sS%Ri2S5ATOPR!s5$S!v=,:!v=2!,7V%F!#n%$f0fDO3S7]Q!#Th%Ff!wV$?O3O1S7^!|x$!#^q$[f3O1f0!{i$f0!#\E$f!#cY$f!#c#'S7_g02@BS7`!x$$f!y-$Ef4p!#]w%2Pf3fGf2O9!#]5-!+zb$Sf!#c5$7a!y=&!&@'%!#]Z,B!yO+!sB$S7b!sd&!uL$!sx/5!sx%5!si%!sc$C!su4C!su+!#KK$7c!sa&!ss%5Of3!sC%2S7d!vo&Bf3O2O2!#_n,f6!t:%6!sj%e!t'&!,jH$!#_-+5aQ!#^v'V!#^v&!#]@%!#Y<&S7fQ!#^l3Q!#^g$V!sR-!#^b-!&2'$!#^b%hO<p+01CO4S7gQ7fQ!#^X$WO!#^X0W!ty%hQ5kQ5mQ5qQ5rQ!#\o'!#Tu'7iQ!#\r-!&a/$!#[r'6;!#^e17j!#\[+^!sj+kQ!#\^-^O!#\^8`!sV+l!s|3mQ!#\\'_!sL+nQ!#\D1!sg$!#WL-!s}0O2Q7l!#8U-oQ!#\8'!tI,pQ!#\07a!sG+qO2S7rQ5OQ7q!s~&!sw'sQ!#\1'!sV,tQ!#\%7b!sG+u!zP%7u!#WF/S7vQ!#\#'!sS,w!#Vl+7[!#W=,S7xQ6!#6l4y!#[t5d!sD+z!s8,!sn,{!#WF&!sS2|eS7}Q7|!#[s+R!sB+~!#[v2SO!#[v6S!wP,!#Xy'!s:'S80!wb-81!#[y+!sH,!#[|9T!sG+3!|_%83!w_184!#[|+!sS,5!#\#8!#dQ&S86!w_%86!w_187!#\&+!sS,8!#\,5!~1'!wn/89!#\0+!~Q+8:!#\35!#eU'8;!s8,!sn,<!#\6/!sS,=eS8>Q8=p-0!s%%Q!#Av=!s%,!#ZP1!#Z9'!s%%JO1S8?O1S8@O1S8AO2S8B!sR08@O2S8C!s:'PQ6MO3S8D!#Zq'S8E!t4&!s/5!tF28?O2S8F!#\+3LQ6PO3S8G!#[n7!#[r-Q!#[m9Q6Sf<!#Zg,<!s='Uf<!#YN%<O2S8HO4O4S8I!#[W2V!sM+;O2S8JO4S8K!sx/O4!#[R8X!s_+:O2S8L!tJ/Y!sg1S8Mf3!sd1[!sH/S8N!sW1O4Q!#[A%!#MU;!s=:lQ!#YYF!#Qv,!#~y$8OQ6i!#R:&!#Y?05VO2O3Q6~!#Xy-8P!#OFC!#XtVz!#RM08QQ!#XD9>O6S8R!#XDC!#TyGt!#Y~/2NO1S8SO1S8TO2S8UO3S8VQ6{Q6w!#Wz'!uqX!uA:?O6S8W!#QYC7;Q8V!v7+X!tTE!#[2W!#^a'!#Sj$8Y!#Ry08ZQ7HO7S8[!tLx!wV%wQ74O3S8\!tJ0!#TBF!wh+S8]O7S8^!#\+a!#]$/!src7;!tn/_!zxgqQ77O3S8`Q6{Q8O!t'+a!t'`7>!#]Z08b!#]Zc!#\c-8c!tlaE!uc$Y!su+d!vhgw!#\X$8e!#Zy08f!#\Hb7;!su/g!~c;@O6S8h!#\66!s$'Q7IQ7LpB212!#Qc$!#Qu$!#Z9$!#Z1$!#Z%$!#Yy$!#Yq$:!#ZI$!#ZA$!#Z9$!#Z1&T5__x10!s5$Ti2U!s5$!#ZA$Ui2V!s5$!#[h$V!#ZV$i2W4__p!s:%Wi2X4__p!#[|$X!#@$P!#Zp'9!#Zp+<O2f6!#D]-i!#Zp+7O2S8jf=!#YO+!#=i$kf6O2Q1_f@Q5Of3Q1Zf<f=O2S8l!#PH+f6!#S2$7SO2S8m!#[W+9f8O!$/V-f9O2O2S8n!#Ec$f9!#[^';!tG+?!sV$f@O2S8oQ1Rf?!s2%p!uG&?!#[[$8qQ1R!tZ'r!sb&@!#CT%s!s=%t!#QB%=f>O2S8ufK!#[N]!#[frT!s+$U!s+$V!#[x$!s+$W!s+$Xf0!#S=%WfH!v:&[fKO1!s4$!#\F-!$D\&S8vQ!,p2%!sP%!sF-!#\T$l!#\T8!sg,w!#G=%YO!#U4&Y!#\T$Wp+03XfH!#\V%GfLfMfRfZflfpftp+03Np+03OO!|K%@!w>&G!#H2$2!u@&VfG!xm%xei2Y3H1!#Z=$Y!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#[_$I!s+$J!s+$K!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!#Z~%!|Z$L!-PZ$!#Wv,D!uh+!-BE%[!#W;$!#W+0!#Uo2!#U]17iQ7jQ7kQ7mQ7nQ7oQ7pQ7sQ7tQ7vQ7wQ7xQ7yQ7{Q!#Oy$7~Q81Q82Q84Q85Q87Q88Q89Q8:Q8<Q!#KU,!~PF!#KO98AO1S8yO2S8z!sB&!#KH16FO2S8{Q!$#t$!#K<'|!#K3&!s/4!t3+!#K}'!#K:+OQ6L!sm0}!#K1V;!#I+-~f;!#K4+;Q8J!$#X6V!sZ090!s511!#J}<;Q8LO4!t1,Y!s`12O4S93!#Jv4!sK-!s2/!#JsF!#IL[!#Hw<=O6S94O7S95!#=>_!#D<$6t!#HQ`!#>I@tQ6{Q7B!#=D&96Q!#K%F!#G2D!#E^D!#D=D!#CZD!#C,D!#BXa!#J'$8\!v>+!v9E!#BzC!#B?D8g!tdG!w|-8!#A|~!#A|0!#As$!#Aj$!#A[$!#AS$!#5pJ!#A?6;O2S99!#AB/9:Q1_Q8jf<O2S9;!#?6%6f5O2S9<!#@,$_!#?X$3O2f?O2Q8mQ8n!#@M%:O2S9=!s\&>!#@P$?O2S9>Q1Rf>!s2%?!tX&!%Nx$S9@!sv$!sX$f=O2S9AO2Q8rQ!#@F$8u!#A3$!s@$B!#@G~!#@G]!#@A%f0Q5OfH!#lD%KO1!#?p%!#c;$EQ8v!#?zH!#?hQ!#?f,M!#?k,!#>S$@Q8xe!s0$!#?G~!#?G=n20010!s#$211000!s'$i2Z1o!sQ$Z!sQ$2i2[1!$Kx$[i2\2NE!s2$\i2]3Hb!#JZ$]i2^2!s2&^Q1FQ7]Q!#si$7_!#BI%!vC$AO2S9C!#BL%@f1O!#{>-12[!xo4^!#t~,!$f^+!$w2%3O3S9D!#u3-@O3S9Eg02A^S9F!sT&A!sj8Kp!$eR$O3Q7M!t:$]!u5'Q!s_,!sT'J!$^0$3O3g02B<S9!%+B'!#u`'p+02PO5g02C`S9HQ10g02D<S9I!tN$!s4$XS9JfHO4O2g02EgS9K!-M&+!$j/,V!s6'p+03I!s1,Lp+031O3S9LO3S9MO3S9N!sh,r!s1'!u^'!su&WO!$j@3Jp+03MO!$]Z%!vg$OO3i2_1l!u|$_Q!ti-9M!t26!t09!t&$!s1,M!t-&S9!$CJ$!sZ2f!wF$!t?&5g!t?,NO2!u$3I!uw$O3S9Q!u|+Rg02FCS9S!sJ0!sE%4O6!si/!vx,!sO$O3Q!vb%TQ!sd$!sE2Q9L!sg%!ue,9T!wi49R!uK$9!/&:+9O!s1,HQ10Q!xk'Q9Jf0O4O!#S?$_f1!tj6!%<v$3JO3Q9PO3S9Uf0O6!so5Q9U!yX&FaS9V!s>,!ss/!%<V$!,uI$!va'Np!$ms'!$\P$Ef0Q!$pY-!s['!sB$Q!$p4,3E!sH,!$nm,!sl%K!sx%=O3O5f3!x6$0Q9!yx$EO1O2O;i2`2N!#4{$`!s+$L!s2'012]f2f0f1O7i2a1!#3b$aQ5wQ9EO1S9We!sK%!#3a+9DQ9W!#3%0rQ!$yZ'RO!$$t&S9XQ!}]-Df!u$$Cp+02NO5!wf6FO4O2Q!#3=7p+03HO3i2b2nb!tY$bp+039!tC&TO1f1O6!${3/!%E7$3GO3Q!wj0!ve$U!}H5H!vi&S9Yp!#4H$S9Z!sr&UO1!s0,f1fL!w|&!sQ&!sL-!$sd&!s9-9Y!wx'!s;,!t0&!$tP+!tL%!so@!sM$!sq9KO3!~%$!$tX$!xo'!sJ,!xt'c4INnb!xj$c!xp-!x]%XO1S9[eQ9[g02H<p+03CQ1jp!$]x$p!zC%!vL'!~M%O3S9\p+02VO5g02I_S9]!sO%9\O2Q9K!+[X1!s`$O4S9^!s?$!~;%0O1!xu,1Fg02K8S9_!s4$DQ9_Q1sQ1D!#4Y$S9`i2d1!xq%dS9aQ9YO4S9b!sh$s!un$!s`&O2S9c!~R$!#57%!#7;%sQ1up!y/$1!ti3IO4O3S9dp+02K!#4++!to09a!u{,Gp!#35$S9eO4!tP-cQ9dO4O3!#7j&!sg$b!s1+!s},f0!s\0!tm/I!tm5KO4S9fO3S9gO4S9h!uO2!|[/ap!yC$4!s93!si$iO3S9jg02KUS9k!sY1!sK%5!us2j!tu<H!tu5J!vd%l!ux4h!ux6!u09J!u05M!s|%mf0!um8!tj+!v['!wW3f!sf%nQ9k!sT6Q9f!uk3!tg8I!tg5L!u^%n!uc2!tJ/!sW%s!s+$LQ!{>&`g02L1S9o!{F-4S9pi2e1x!uX$eS9q!vo'4!vZ>i!ta3NO4S9r!#9p%0!y{3!wt1MO4O4S9s!#>G+f!ul-1F!|^+Q9p!sH&e!tc&S9tg02LN!uT'0Q9qQ9c!sD%6!yY2m!t|'t!t\?LO4O4!#Cl%Lj!uT'rQ9sf0O5i2f1XpB212f!s+5Q!#4%$I!tM%2e!s<0!{>$IO2g02MKS9u!-w[Gp!#5I$!%8W&VO!->1$p+03!-j<9!sM+!$8d$!#7Z%!sW%7!sW$g!ub,!-jK'!sR$!t;$!#PR%i!tK,jp!#bZ&!vG1HO4S9vQ9!+hi%1op!#>L&HQ9!';m%!+r_%p+03G!#@&/!#F]'Q9Q!-jj$!tL%!uJ%rQ1tQ9vQ9!&G~,x!%lV13HO4!s93!'\&/!+I|/!u#+w!s<3!sZ0!+:</!t3+~!sW8!$w|+!#A<'!%fH$3!%yw$3!-k5<!vH,!'hv&!s8$!'Yl$3!-kA0!s@%!xG,!'JU3!uN%xO1S9y!&ag%!s^-f!s^/;!s^5zO1S9{O!'<@23!'J^$9|!sh,O!${f-!s},?!}O$!'Tf%e!sR7e!sR2!,O9'9!'U:+!t>%O2S9!'hC&@!u:+!-Ut/!s9$O!&[d+!s3'!&Kd&!{$'!&D?&3E!#Ts%!z0$!|T'O!&D?-3E!%?X%!-l1_!s-$1S9!'eu&Kp+03!'UZ13S!s;%3S:!-cl$Pp+03!'U]$S:1!zD'!%u>63!'U`23FO4S:2!%uAA!%#P%!tw$+03OO4O3S:!{V+!%nE+3!'Uf%3!'Uf,3MO3S:!w?%!%hI/3!'Ui63!'Ui+S:5!s[/p+03!%f`13!%f`/S:6!t`$Q!#Ea-GO3S:7!tx,!#Ya$!%ff&S:8Q!%\-/3Tp!%%b&PO4S:9!%Z6$3!%fl%!#H[&R!sL$O4S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:C!#7_$fS:D!#7T'9~p+02oQ:D!#7\5D!#7\+U!#7\%S:E!tK&!sP$!#7_5U!#7_'!#G|%G!sW%!#7_3G!#7_-U!t>$O2S:F!s;$i!tQ,jp!$L6&!#7b0GO4S:GQ9Y!#7b-!w^$!s;$3S:H!s>$!#7e+!#Q^0UO1Q9ZO3S:Ip!#:&,rQ1tQ:GQ9l!#7^=G!#7^4J!#7^?!sW${!sW3S:J!#7^=G!#7^4J!#7^6!uj$J!{a&C!#RZ,0!#7a=!vG%O7S:KQ!#7d'D!#7d%FO1O2S:LQ!#7/-D!xO-!#7g4!wT$!+q}0!s[&f!s[/;!s[5!+r-3!sV&O1S:O!se,!#7a4U!#75':!+r7&!sR7e!sR2!+r=':O!#7a+!#OD%S:P!#7a1D!#7a4D!#7a-D!#7a1D!#7a1D!#7a%U!#7a'U!#7a2D!#7a%U!#7a\p+02kQ9u!}r,C!}r,!/;3&S:Qp+03B!}r=T!}r+!#3p%!uY$BO7S:RQ!}u2FO3S:SQ!}x+!#4i$O2S:TQ!}x/!#R[&BO1Q9^Q9eO5S:UQ!}h+C!ss$Q9eO3S:VQ!}h1E!}h0!/;c+9e!#cO%S:WO3S:Xp!#5h&YQ!}{+9^Q9dO3S:Z!s:'xQ:2!}n3!#Qd$:[Q!}q;FO4S:\!s<3IO4S:]O3S:^Q!}w;F!}w5!t<&_!}z3!u|$I!#:]+p!#f'+5S:`Q!}};!v\%O7S:aQ!}}+C!}}&E!{9%bQ!}H/C!xZ-!}}5!uc$cO1S:dO4S:e!sa3f!sa/;!sa5fO1S:gO4S:hQ!~12!/<r$:i!sk,O2S:jQ!~42!/<U+:!+L+,!sU'kQ!~72!sU-!+W4%ZQ:i!~7,!/=/%S:lO2S:mQ!~:/C!'$G1!%Os$!'$G&S:nO4S:oQ!~W+!'q=-3!'q=1!{a%pQ!~Z/!'q@%!zv%!}A'O4S:q!~]/!'qC%!sB$3S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2S:xO2S:yO2S:zO2S:{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;7O2S;8O2S;9O2g02N@S;:Q1OQ1IQ1KQ!/hV&p!%BH'O4S;;Q1NO3S;<p!#95&CQ:Qg02OQS;!w2$!zv%2gp!%FH'Q9F!%#z$P\S;>!s1%QfS;?!t86!%C_$O4S;@!t8$Q:Ef0O3i2g1zpB012gQ9u!$d0+:QQ;>!#D@$@O!$4h&?Q:QO!um$AQ5o!$by9R!$by1!$[/';B!$by;R!sR-!$by-!'}:$!$by+f~O4S;CQ;B!$4,%SO!$bv0S!zL$;D!$bv8F!tY+EQ!$bv-!+Tj$!%@_4H!sV&!$b/1;F!$c,+!%;_&S;GQ!$c,-ZO!$c,8\!sV+H!s|3I!$c,+!%;i';J!$c,2!sg$!$c,3!s}'O2Q;H!#~N,;K!$c,+!tI,L!$c,8]!sG+M!x/%;M!uu0S;N!$c&+!sS,O!$c&8!$f?';P!yW$Q;P!$^I0;Q!$c&+!sS,R!%@-5!$f4&!$^I-;S!$c9+!$fT';T!$ch,l!sD&`!$^7,;U!$c#/!$f8';VeS;WQ;V!$c#+!%;c';X!$c#2OO!$c#6O!wJ,!yX+!s:,!tQ,Y!$b|+!sE'S;Z!$b|8P!sG+[!wY&[!wY2\!$b|+!sS,]!$b|8Q!sG+^!wY&^!wY2_!$b|+!sS,`!$b|5R!wY7a!$b|+!~T,b!sd,8!tx'S!wY/c!$bj/!$f/';deS;eQ;d!$/IB!$>27HO2S;f!$=0&{!$=0+8DO3S;gO3S;hO3S;i!$aA1S;jQ!$=3C]f8Q6UO4f8!$;S+8!$;x,;k!sB/!$<T&!sH-!sT1l!$=0:S!sZ;!$>84!t'<mO4O4S;n!$`u~!%-Y%!$`e92a!$`e5;o!$>?s:O6S;pO7S;q!$>?e!$aR+;r!$<Cd!t?A`!$9O0;s!$<p~!$<p&!$<C,!$;W972!$;WF!%5X%B!%;i&FO2!xW,7!$;]~!$;KI!$;B'!#7\+f8O2S;t!%1P/;uQ1_Q7Pf9O2S;vQ1RQ7Rf7O2S;wQ!%0{$7Uf4O2S;xQ7VQ!%0^$8Q7XO2S;yQ2YfA!0&e&f8!u~%!%0@X!$:1T!$9w+!#I4%!#QT&hO1!tX$!%o,/!%zE$6p!%nB/;z!#Cu$T!$S_1h!#77'{!#H?%h!$SG8!sO,!#:}&UO!$:]&!#]C%S!sQ,f<fCfJfVfhflfpp+03IO!$:4$@!%&f,!u='g!u=&S;}Q!tw'S!#En'RQ;}O2!#p]&!$;$d!z]%!$;-GQ;AeQ65O4Q;?Q;<!#G^%3eg02S2S;~g02SRS<0Q!#I:'O1O1g02T[!s6'6O:Q9uQ:RQ;9p+02c!s4$SQ;8p+02_!s4$TQ;7Q1`!{:'!s/&g02UkS<!#VJ$!vH&V!t+$W<S<2!s5&f1!#tE$h2rp!|>$hO2i2i2af!s4$iQ:Fp+02[!t$/Q!s{%H!s{&XO1Q!sv%X!sv'!sp'!sY3I!sY&Y!sY+YO1f2!sY,!#Ww%Y!t-$!%/-$!sb'K!sb&[!sb+[O1f4f!#_P&!#Ph&L!y/,\!ue$XJS<3O2g02Y_S<!#H:,!#^p'!sa<[5S<5!sa$\IS<6!tF&\O1f5!%@Q$!sb>]^S<7!sb$_3S<8!sb-1O2!&EV$!ub$]!sd$!ub$!ss+N!ss,^O1Q<3O2Q<!#Gb,!u04O!sW,_O1Q<5O2Q!t~+_O1f8f4!t~1!sX37O2Q!tt+_O1f4!tt'!t5-P!s[,`!t54`O1f9f5!t51!sX3!t50`O1f5O2O4!v%&a!sX$!v%1R!sg,b!tA4bO1f;f7!tA1S!sX,c!tA4cO1f8!tA$:D!|?2!y~&U!sb&f!y~+f!{=3!|%%f=!sj,!sa%T!sa&e!sa+eO1f>!sa,f9Q9u!tx8d!xU&S<9!xX,dO1O1S<:!x[2!s]35O2S<;!v4,dO1f=f9O3S<<O4S<=!sa=7O2S<>!v=,dO1f9O2S<?O4S<@O2Q!#WC:Pp!#rn$!#W@$<Ap!#bf&SQ<9Q<:f5p!#sE'!#V;/<9Q;~!%a//8yO1S<BO1S<!%a1$<DO1!#7m$P!#7m'OQ<!$j7$<E!#V]<b!#V]1b!#9l&<F!#V];b!sR-!#V]-bO!%:X4OO4S<GQ<F!#V`%cO!#V`0!&5h$<H!#V`8!%0c'<I!#V`/V!#V`9!%m2'<JO2S<K!#>G-S<L!#Vf+j!sO+M!#Vf/j!t#18w!#VT1<N!#VT+k!sj+O!#VT2lO!#R0,8vO2!sp$!#AQ'<P!#VE+!$jF'<Q!#VE8m!sG+R!wo%<R!#Qj0<S!#VE+!sS,T!#VE8n!sG+U!#Qj$<U!#Qj0<V!#VE+!sS,W!#VE5!&-5/!sd'X!#VE+!sF'S<Y!%:X44!&,@&S<Z!s8,!sn,[!#VW-!sS-\eS<]Q<\!#VW+!#X:'<^!#VW2_O!#VW6!#X,'<_!#VZ-!s='!wn/`!#VZ+!s\,a!#VZ8!#XK'<b!wn&b!wn2c!#VZ+!sS,d!#VZ8!%?Z'<e!wn&e!wn2f!#VZ+!sS,g!#VZ5b!wn7h!#VZ+!~Q,i!%:X5!%?f'<j!s8,!sn,k!#Vl/!sS,leS<mQ<l!#JjA!#Ut,!#SYD!#RBD!#Q`D!#Q3f!#P^~!#P^~!%l&$TQ2bO1S<n!#Pf~!#PfV;uQ;vQ!#P'$!#Oy'!#Oo4!u/$!#Oo~!#OoF48O1!tX$!{U$p+03d!#ON0!sG$!{q%o!#ON$!s8$!#ON4!sO-p!|T&eO!#ON&e!#ON$c!sQ,f<fCfZfffxf|p!+|S%3Y!#OQ<47!tw&S<q!tz+c!#>b'bQ<q!#OQ~!#OQ><E!#OQ+<A!#@t%<0Q<:O1O1O3e!#O/$<=Q<@!#B3%!#Ak0;Q<<!$ay$!#Ak6;!#Ak2!s%w<D!#UK-!s$7S<r!sIEsO1S<t!#CG5;!#CG$u!#CG3!#B22!#Ax1<IQ<LQ<MQ<NQ<OQ<PQ<QQ<SQ<TQ<VQ<WQ<XQ<YQ<[Q!#<<$<^Q<`Q<aQ<cQ<dQ<fQ<gQ<hQ<iQ<kQ!#7p~!#7p~!#7p~!#7p~!#7pH2c!#7h~!#7h}!u/$!#7h~!#7hK2cO2Q<n!#7h/!#7V9!#7D|2cO2S<v!tV+!#7D/v!#7D~!#7D?u!#7D0;!#7D&<O1!#7D&!#7;6>Q<?!$eR$!#7;6>!#7;~!#7;&!s%~!s%$<s!#7h4wO1!s$~!s$6S<x!#UI7>!#9$$y!#9$~!#9$~!#9$~!#9$~!#9$~!#9$j!#ns-7=O1S<z!yc'{!#J+~!#J+~{!#J+~!#J+O{!#ru$5XO1S<|!#9J~!#9JD<{O2S<}Q!tV'!#9J/!#r;~!#r;?<y!#9J0>!#9J&!&m>$3eO:!%@=$O4i2j2B!$ga$ji2k2B!#gi$kf1f0O2!%/',12!s/&!sF$Li2l2B!%R'$l!sRC!s+$h!sL712e!sL1i!sL=Q9uQ:UQ;6g02`!$Sc$p!$F&&!$?6$!$J22p!'-S%!$>u&1!%-h+9Y!&n>'!%$A-f1!$}o'f1!s@,!$x#&f!%$e$!$yW&!%&J$f!$x^+f1!$f^%Q!%0C'1!$xL/!s?&fIO3S<~eQ<~g02amQ9Jf2O1!$~V%DO1O2g02cDS=!&d,$0!sG53S=1Q5wQ=1O1O2Q!sO/3!sO+E!sO%2!sO$2O1Q!&$m'D!%~>'!{<'!&#3%!#Qp%EO!%}B%!s{'4!s{+F!s{%3g02cd!$oA&JfM!#ju$G!%#=-KfMp!$K9&UO5f3fLf0O:!s|$F!sV&!%+R%!$]t$!wi/!$wp'!#p{$!%/I$!v^&P!$^o%!v72K!wq$!u[+J!&&I%!u[/3!u[-KO2O2i2m2EIpB112mi2n4Hb0L!s4$n!s+$!%4f3H!tg,Np+03Q!tg,p+03I!0+n$!tj&!tT$!tm+J!tm$5J!tm&I!#4C%K!tp0!s8&!ts+JO!&%C:\!#mi1!$@w'=4!#mi;\!sR-!#mi-\!#mi5IO4Q=4!#@X%]O!#mf0!+q_$!#mc7!$<~&Q!#m`-P!#m`9!$;w'=5O2S=6!#92-!#m]+d!sy2!s;'O!$EB6f!sy+7!#:N0!#mi+!'>N'!#mf1!sa$!$E<3!sw'O2Q=7O!&YW0!sG0!#mo8!';?&S=8O2S=9Q5OQ=8!sx&!sq&!#mo'!';l'!#h|-;|!uq%;|Q!&YE3!s\$!$-B&!#mT5i!tL+:Q!&YH1!sF0!&%'5!#qs'=;!s8,!sh,!$E#,!sP,<eQ=<!#mK+X!w/5!s>$YO!#mH6Y!w/,!y7+!&`}'==O!&]r5Y!wA;!sD$!$Km'=>!|8%=>!w>5!sP0!#m<8!$K_'=?!wP%=?Q!&]o8[!wP8!sA$!}V,@Q!&]r6\!wP8!sA$!$K<'=A!s8,!wP3!sP2BeQ=B!#Cn&!$Cm$!$Ch2RQ1Df2O2S=Cf1!$As,=D!$AlC!%l`D7B!%l`$=E!%l`0=!&J&+=F!#FqH!u<'RQ1Zf0!uV$f!#62'f!ug%!u>%G!#EL4!#S'$^!v>&!'MB$3UO!t;%@!#6v/!#u9&!vg%!#CA~!#CA:O!#Bi$m!s+$n!s+$]f6f0f5f4f1O!&@B$!%JN$mf0O!#>A$3O1Q!',}+!#<d'f5p+02Uf3O7Q!',u+!&=8-3S=H!{T&2X!%c|'S=IQ1!'#X/!&<X$!#u1&!|v,!&<k&!s8&7e!&u^57e!&uH0!sX%!s$'S=J!#=F+GQ1[f7!#=F07!wY-H!#?{%!t}+!&y3$=K!t}39!t}<9!t}-!t/%!sR$!s?&S=L!u86=L!u829!u81M!tM3:!tM/S=N!tP0:!tP4!&yB$!s?%S=O!tP7O!tP2:!tP,S=P!v`,KQ!1FF$!v`/;!v`-LO!#C]+!t|'<!t|1Q!t|0=!t|4=!t|%!s?$S=R!t|7R!t|2=!t|/S!t-0>!sm%T!t10>!t1%!sB&U!t17U!t12>!t1'S=V!v,,OQ1[f?!v,1?!v,-P!v,'!t]'@!tA%W!t]0A!t]%A!sB%X!t]7X!t]2A!t],Y!sr0!&Go$!1C1$S=!'2+/S=[!su'!'2/1!sU%O2S=\!uR,SQ1[f!&H%0fC!uR-TO!&GT1D!tI%D!sY$!tF0]!#R;,[!/@}$S!1%}$S=!''\1!s=%O2S=_Q!&K2$\f^p+03[!%Ix$Xp+02ffDf]!#I[%!s<%O3S=`fB!#I`+YQ1F!#I8+0!#GI'Z!#:u$012^!%LZ/YO1O2fGf0O6O!#Q+$aQ5wQ=`O1e!&LB1F!u6%!$yd$=a!#?o+!vH-!s8&!#Ub%!sB&!sa$O!&L?2G!su%!%3A%!#?Z&!sr2!%]G/!sr%!sW%!wu+XQ1[!0oR&!t%'H!wu-Y!wu3!sC$S!sY'!#@2&O2!#J^+!wV$I!u]%b!s_,I!s|-ZO2S=c!#J^9l!#J^1!$58'=d!#J^;l!sR-!#J^-!'?>$!#J^0YO4S=eQ=d!#Ja%mO!#Ja0m!u1%f!#Jd8!$10'=gQ!#Jg-`!u{%!#Jg3b!sV+hO2S=i!#Io-S=!&M8+4!#RE&S=!&M8/44!t#5!s>$!#;B&S=lO2S=m!t#1n!#Js'45!sO+o!#Jv1!sj%!#Jv2!t$+O2Q=!&M;-=p!#Jy'!tL-q!#J|74!#;g&S=rO2S=sQ5OQ=r!s~&!sw't!#K#'!sV-u!#Fj/<p!zY%<p!$4n0=!&M%+!$%y+=w!#K044!#<d/!sd'!&M8+!sF+S=!&M854!#;{'!s5+!sk,z!$9[/!sP'S={eS=|Q={!#K6+!$T;'=}!#K92iO!#K96i!wJ,!ya+!#MI+~!w\->!#K<,!sH+>1!#K?8!#M#'>!t$$OQ>2!wY1>3!#KB+!sS,4!#KE8!$@P'>5!wk%>5!wk1>6!#KH+!sS,7!#KK5l!wk6>8!#KK+!~c+>9!#KN5!$@E&!s5,!sk,:!#KN/!$@o'>;eS><Q>;!&$XM!&K|=8E!&#:M!%~}2!#LP+>=O4f2Q!%~[/93!sT,!$iT&!&#Y$S>>f;Q!&~7&!$gx~1DQ!&I_=2MQ8SO1S>?!$h$5>!&t$C!%~_a!#O=+t!&vC$!&BWk!&#^N!&F5WwQ!&GK/>AQ7H!t9F!&zzC!&zHD!&#<~!&#<I!ut&6!wsg!&Cb$!&M~K7!#UB0!s$;!%~r~!&u#E!s%%9:Q!%~8'2f;!&tn$!#7~$f<!#CQ&f8!&@:+!#DU'f8f7O!&@7/8O2S>BO2S>C!#Qd$f9O2S>DQ9>Q9?Q!%~:$>Q1Zf=f<O2S>E!sa$f<f!#\N%1Zf?!#6>%F!&B5,=!s:&Gf>!#w1W!s+A!%~Qg!&tf04B!#8V'HQ1S!0i+%!s?'!#wR$B!$BN8!s`,Ip+03m!#9O%!'Xa'3o!#Zi$nQ1[f]!#wf%DfLfbfcfpp!-0Y&Gp!,j=%3cp+03dp+03eO!#ZC$!#[D+f!#_c&!#:Z$!#[A~!#[AAf!&?D3Z!uh+!,j`%!#Jg&5KQ=bQ!#IV2!#HA2!#H/1=gQ=jQ=kQ=nQ=oQ=pQ=qQ=tQ=uQ=vQ=wQ=xQ=yQ=zQ!#B9$=}Q>0Q>1Q>3Q>4Q>6Q>7Q>8Q>9Q>:Q!#=pJ!&>:96O!&c9$>J!&>2&>K!sS&!s/9!&>MT:!$~_,:!#>K+!s=-O4S>L!%#@4!s_2!sT/M!&>O:!t;8Y!s=/S>NO4S>O!sE,!#?Q&:!&?3$:!#?NK!#>/D!%#1S<O6S>PO7S>Q!#8u`6!#fr/!#=jY7GQ8]!#==~!#==~!#==6!'62bw!%%f/!whaD!#=_9!s[@B!#l90>R!#=h~!#=h7!#=bE!&=J6:!&Wc1>SQ!&=G$;O2S>!%$s$Rf3!#=}'3!#=d-7O2S>U!#>/-7f6O2S>V!sL%!sB$!#=}$8O2S>W!#=D'5TO2f>O2S>XQ1R!&VH%>!%`K%f!+in$S>Z!$5~'<!t^%[!#>L$>f:!#>8'!#tf$S>\!&>{$r!#>5~!#>5O!#>/%>H!#=nA!#=\$n!#=\6!#=W%p+03m!#=\%!#=ZF!#<h$@!#^L%l!#=\%!#=R~!#=RG!&=O8!sN$Zi2o3_H!#cG$oi2p3_H!$4l$p!$4f'11!$5Z7i2q2Q!t4%q!sREr2_H!s2$r!sREs2Q!t_%s!sR?!'5c$t2NI!sR$tf0O1i2u1si2v1ei2w1n!uo$12u!uo%12v1112w!sa$u!s+$!#t~%!s+$^O;Q9uQ:VQ;!%dW$!'AO%e=S>]Q:\O1Q7!+LC+!sA$fBS>^!sA9gHS>_!sA9hOS>`!sA/!%xk80!s%$!s/A!#3g$!s/AEQ1@O1S>aQ>aQ1`Q!s/3!#s0$!&=<-p!%n|&VO3S>!0#;&;Q1IQ1J!%~~$O2S>cQ1L!s4%!&#N'f7f3O4!'|X22MQ!-9i%!$KH&>dO4S>eQ1IQ!sm88f4O4Q!sL%f!sL<9f5!t;9V!t;1gO4S>h!sm<:f6!sm9U!sm1iO4Q1MQ>cO1S>j!#Cx&S>kO3S>!/qm&!%&j-g02i!1>u$9O1S>mO2S>nQ1IQ2Bg02jdS>og02kiS>pQ1=Q1Zf6!#6R%qO2O1S>r!sS%Q>oQ!sI+5!sI&!27V$>t!sI64!sI&u!sI%v!sI6!'/A$S>wO2O!%Zj->xO3S>yO3S>zO3S>{!%%E1PQ>q!u8+lOS>|g02mTS>}g02n3S>~g02nPS?0g02nnS?1g02oLg02ojS?2g030HS?3!vw0?4f2O2!tS-?5!tD5s!u;'|Q>}Q>~Q?1g030fS?6g031DS?7Q?0g031bQ!t-1O1S?8!$&{$!t0,9!%/^0>u!t,47Q!t}$2@Q?6Q?0!s{6:f0!s{1!+jI,i2x2j!#5s$xO2i2y2j!$E]$yO2i2z2j!#57$zO2i2{2A!'Li${O2i2|2A!s^%|O2i2}2A!s^%}O2i2~2A!s^%~O2i302p!s^$30O2i312!&pg$31O2i322!&q'$32O2i332!'Lw$33O2i343LA0!s5$!+_J+:Hp+02S!#4R$Q>]Q9w!#4h2Q>^Q:]!s<5_!s<8`!s</!#57~Q!#5/QVp+03YO3S?<Q!}l4SQ>nQ!{[4SQ>qQ!zS4SQ>sQ!y_1SQ>uQ!xu/!xo'!xi'!xc'!x]'!xW'!xQ'!xK'!xE'!x?'!x9'!x3'!x+2!wi0J!wi8J!wi8J!wi~!wi]Wp+03ZO3!wf5T!wf8T!wf8T!wf5T!wf~!wf<!%qv%!&GY%!u[+Lp+03!0$Z$0!x+,!%pL1LO4!x<7!sL2MO4S?=!xO7!s<-!xO~!xOTZp+03]O3S?>!xR5W!xR8W!xR8W!xR5W!xR~!xR>!wd=NO4S??!wd8?!wd~!wd][p+03^!}57X!wa8X!wa8X!wa5X!wa~!wa:!}3&!|{%!uY,Pp+03S!}31!x#4P!}37`!sL3Q!sL-!x4~!x4T^p+03a!x47[!x48[!x48[!x45[!x4~!x4<!wF=R!wF~!wF__p+03b!wF7\!wF8\!wF8\!wF5\!wF~!wF8!|R&!|B%!uW,Tp+03W!|R1!wd4T!wd~!wd_bp+03e!wd7_!wd8_!wd8_!wd5_!wd~!wd:!vv~!vvTcp+03f!vv7`!vv8`!vv8`!vv5`!vv~!vv6!{Z&!{J%!uU,Xp+03[!{Z'!w4~!w4Iep+03h!w47b!w48b!w48b!w45b!w4~!w40!v[~!v[Cfp+0!18^$mQ1Ff<Q>k!#wh$!v9-c!ve8c!ve8c!ve5c!ve~!ve-!zk&!z[%!uW,\p+03_!zk'!w$~!w$;hp+03kO3S?@!w'&>!w'7e!w'8e!w'8e!w'5e!w'~!w'$!vW~!vW:ip+03l!zY+?!#cA%!#d_'!#dB'!#c\=;f6O4Q>iO4Q!#c3+!wB4f!wB8f!wB8f!wB5f!wB~13!#?`&!{/%!v=,`p+03c!{?C!w]ukp+03n!w]+A!w]W=!w]Hh!w]8h!w]8h!w]5h!w]{!w1~!w11lp+03oO3S?!'/|%fB!w4<!#l@65O4Q>gO4!sI<>!wNHi!wN8i!wN8i!wN5i!wNy!{}&!{m%!vR,dp+03g!{}:!wiunp+041!{t+D!wfN<!wfE@!wfHk!wf8k!wf8k!wf5k!wfs!w:~!w:$op+0!1&'$!w:$E!w:3!#uz6!#vH&!#4A=!wTDA!wTHl!wT8l!wT8l!wT5l!wTq!|4&!{|%Q?@!{}/!w`t41p+0!1,a$!w`$G!w`E;!w`E?!w`EC!w`Hn!w`8n!w`8n!w`5n!w`k!wCz2p+045!wC+H!vL<8f3!w:C<!w]E@!w]ED!w]Ho!w]8o!w]8o!w]5o!w]i!|7&!#H|$Q?A!|7%!wir4p+047O3S?!3;k%fJ!v[<:!wlE>!wlEB!wlEFf6O4S?C!woC41!wo741!wo741!wo441!woc!wRq5p+048!|=+K!#4Q=!wOD?!wOEC!wOEGf7O4S?D!wOD2Q!$/h&!$-M/7!$-M$?EO2O1S?FQ>z!-cX'!sa,?E!wt52!wt52!wta!|]&!#F@$!w;,0p+04!uG$!|l>!x7R7p+04:!x7+M!v~<=!x7EA!x7EEf5O4S?G!x:AIf9O4S?H!x:D4!x:9!+pw$S?I!x:%J!x:74Q?I!x:54!x:54!x:[!wfh8p+04;O3S?!#~7%fN!#5$=!wiDB!wi<?C!wZAJf:O4S?L!wZD5!wZ9:!wZ&M!wZ%N!sI'rQ>y!sl$!wO15Q?M!we55Q>q!we25!weY!|q%!|a&Q?B!|b7!wqR:p+0!16t$!wn$P!vi<@!wnED!$?d+?O!sL<Hf8O4S?P!x$ALf<O4S?Q!x$D7!x$9<!x$&R!x$%S!sI6!%HG$S?T!sI%U!xB97Q?R!xB57Q?T!xB27!xBS!w}_;p+0!1;E$!w}$Q!#55=!w};?G!s=9H!w_AMf=O4S?V!w_D8!w_6>G!w2%W!s?&?J!sH'tQ>x!sm&4!sm3G!wF58Q?I!wF28Q>s!wFN!|Z&!#B~$Q?K!|Z-!wRR=p+04@!wR+S!vY<C!wR=D!|E&X!sc<Kf;O4S?Y!wdAOf?O4S?Z!wdD:!wd7F!wd%[!s?37Y!s?%\!w}'F!wt;:Q>F!wt5:Q7Y!wt2:Q?E!wtH!wWV>p+04A!wW+T!vL&!#4B4?P!wT9Q!w'APf@O4S?]!w'D;!w'68!$KG$?^!vj'!#4I&?U!sQ'v!/$+,!w'7;Q8s!w'5;Q?R!w'2;Q?T!w'F!{q&!#=L$!ve,<p+04?O!#C@$!wFO@p+04CO3S?!1fh&V!w%4C!w@9L!{n&`!wC<Nf>O4S?a!wiARfBO4S?b!wiD=!#958B!#8j%c!ws%d!|94\!s?%e!x''!#>Y,!x'A=Q?c!x'5=Q>\!x'2=Q?M!x'@!wWMAp+04D!{w+W!{w'!#3t3?Y!w]9Z!w4ASfCO4S?f!w4D>!w49C!w4&g!vs%h!vs'!#47&!#4#-!v|A>Q?g!t/'|Q?4f3O!$Py,!sS4>F!w;2>Q7Y!w;>!|8&!|$%Q?_!|%5!wG9Cp+04!,_6'fY!w#4H!w>9V!{u&i!wA<QfAO4S?j!wgAUfEO4S?k!wgD@!wg9E!wg&l!wg%m!sI6A!sI&n!sI%o!wx'!#>%-!x%@@Q?l!x%05!x%>@Q?n!x%2@Q>G!x%8!wdDDp+04GO3S?p!wg&Z!vh&!#464?a!wp9b!wGAVfFO!#^VC4A!wD9F!vy&q!$\c$!vm%!#4A&!#41/!w#@AQ?q!w#06!w#>AQ?c!sS-8!$\Y0!w>/AQ>\!w>6!|9&!#8Z$Q?p!|9+!wJ9!s'$I!|0+\!w#4Q!w>9]!#KY@TfDO!#YzAXfH!waFC!wa9H!wa&r!{\%s!sI6!,<'%?t!sI%!$^p&!#>?/!w~@CQ?r!w~08!w~>CQ?t!w~04!w~;CQ8!#GV0!wa;Gp+04J!wa+]!vh&!#4C4?j!wj9k!wGAYfI!wGFD!wG9I!v|&v!v|%w!vs'!#4Q&!#47/!w,@DQ?v!w,09!w,>D!#4[08!#4[3!sP/n!sP-:!$e$0!wD'!|<&!#48$!wA,Hp+04KO!$DZ'!wb4Ip+0!1G3$!wb$_!wB4Z!wY9f!|EAWfG!|EC[fK!w|FG!w|9L!w|&x!#5$-!|K'!|10!wy@GQ?x!wy0<!wy>G!|U18!|U4!sP/!|R/:!|R3!|=,!sY+H!u^9!'>=$S?y!z\%z!uO'!ze8!ua@HQ?y!ua0=!ua>H!{118!{14!sP/!{-/:!{-3!zZ-!zJ%!z9,Lp+04!$_o&!sw+J!v#9O!v#$!u|%{!sF6K!sF+!sC6G!sC3?h!vLBKQ1ZfP!wC&|!vV0@!vV>K!yf18!yf4!sP/!yc/:!yc3!y74LQ1ZfQ!t`&}!t`0A!t`>L!xe18!xe4!sP/!xb/:!xb3!x6+!w~%!x6,Pp+04S!x63NQ1ZfS!t~&~!t~0C!t~>OQ!w508!w54!sP/!w2/:!w23!v^2PQ!vT08!vT4!sP/!vQ/:!|85o!um,!u},Tp+04W!u}3RQ!us08!us4!sP+S!up1:!up49uQ!$s+'!$UD04VO4S@0!$s?6!s<+S@1!s?-_!s?/!$[,0!s?-!$V:~!$V:T4cp+04!$RB64!$V:74!$V:74!$V:44!$V:~!$V:5S@4O2S@5O2S@6O2S@7O2f}Q9uQ@1Q@7fy!s1$2Q@6fu!s1$3Q@5fqQ!'o=,@4fm!s6$!wP~!wP>bp+04e!#>t'x!$J|54^!wZ8^!wZ8^!wZ5^!wZ~!wZ-fi!veC!v\uap+04d!v\+wQ!#AY$!$FMOs!$/NF4]!wJ8]!wJ8]!wJ5]!wJ~132fe!wB:!w9u`p+04c!w9+v!w9<!w05n!$&dDr!wSH!$hM74!$hM74!$hM44!$hMyfa!wK1!wBu_p+04b!wB+u!wB3!vn5i!$&1Dm!w\Eq!w\H!$qK74!$qK74!$qK44!$qKqf]!';y5!wKg^p+04a!wK+t!vT<d!#}=Dh!weEl!weEp!weHZ!we8Z!we8Z!we5Z!weifY!w]B!wTR]p+04`!wT+s!vC<c!wTEg!wTEk!wTEof_!wT&S@8!wW?Y!#N^8_!#I`$@9O2O1!$3@6YQ@9!wy5Y!wy5Y!wyafU!wq9!whR\p+04_!wh+r!vW<b!whEf!whEjfZO4S@:!wk$S@;!sO<nf^!wn+<!wn?X!wn9^!wn&=!#S19Z!sF&>O2O1S@?!$-R8XQ@=!x;5XQ@>!x;2!%,PYfQ!x30!x&R[p+0!1\H$!x&$q!vk<a!x&EefUO4S@@!#pV$@A!sO<ifYO4S@B!x0&C!sO<mf]!x0+D!x0?W!x09]!wh&E!x0:Y!sF&!$&j$@G!sI6U!sI&H!sI%I!$&k:WQ@!$C@5WQ@!#uL2WQ@H!xUNfMQ:D!xDSZp+04]!xD+p!w#<`fP!xD&S@!$LZ<dfT!sL+!$HW<hfXO4S@L!xD&!$Co<lf\O4S@N!xG&O!xG-S@P!xJ4V!xJ9\!w_&Q!xJ:!-:C%@R!sF:T!sF&S!sF7?|O!%PB/!xa8VQ@Q!xa5VQ@!$+I2VQ@S!xaFfI!xY7!xP9Yp+04\O3S@!+kJ%fo!w6<_fO!}qCcfS!xP+U!sL<gfWO4S@V!xP&W!sO<kf[O4S@X!xP&Y!xP0ZO3S@[!xS2U!xS9!'y6$S@\!x3:W!sF&]!x38~!#cM-{!x<BUQ@!$%0&!#_a$K!#\B-S@^!sV5]!xV2UQ?~!xV>fE!xN-!xE9Xp+04[!}o+n!w$<^fN!xBCbfR!xB+_!sL<ffVO4S@`!#A%7@:!#EK2S@a!}W4T!x&,@?!wk6V!wk&b!x3:!'Sw$S@c!sF:N!sF$!}G7S@!uT$e!t]2@>!x70J!x71fO4S@g!sY3b!sY-8!4@7$!sY,hO4S@i!sV0c!xW6fA!#bW%!xF4Wp+0!1|#$!xF$m!wU<]fM!xFCafQ!xF+j!wx4@!x79B!#J\CS!x4-!#;O&@I!wU3?}!|b/z!|bBSQ@F!wQ0I!#iE=SQ@H!wK0E!#f}=!#hn-:!#hn2!wZ%f=!uy$QQ>cf0Q@aO3S@k!&y4-4f!wi'Q@Tp!$?m$S@l!&yD54fO!&yD-@l!&yD'!s_&!&yD0@TO!&yD-4A!+{X0@[!y7,!sK$2!+j`+!s}%foQ@Z!tV0fo!tN/ZO!&z=%Q@Tf?O6!&zH->c!tC$1ZO3S@mei353HbspB0135i362!s2&6Q>cQ@kQ@!&M0+136Q9uQ!|]%!|0%!{[4!w</B!|31nO4S@oO2S@p!'e}<4Qp+04PO!'e}%@!v|$Up!#3L&@df:p+04Mp+04L!':{/>nQ;~Q<rO1S@rO2!sr$O2!%t5$4PQ>nO2O2S@s!'ec;4c!&S@04!'YE'@t!&S@:4c!sR-!&S@,4c!&S@42PO4Q@t!&1z$4dO!&S=/4!&uM%!&S:54!-Sb'!&S7,4W!&S784!&p{+!%yF-!&S-+k!ss2!s;'!&S'7!&Ie'@!-Vu1!&R}+!&K@'!&Rz1!sa$!&Rz3!sw'O2Q@u!&vr5!sG+!&Rt8!'d@'@v!wo%@v!uc0!&Rn+!sP'!'e]74!'dJ'@w!v$%@w!&w%8!sP+!&Rw45!'dD&!&v~6!sC,!&Rq351!tK+x!s8,O!&v~5!sP-yeQ@y!&Rn'4_!w;5!s>$!,}L3!s<,!&Rk0!s:-O!&v{2!sB+!&Rb74!'ct'@z!wJ&z!wJ5!sP0!&R\74b!sn+{!wJ&{!&v{8!sP+!&RV4!}Y+!&vx6!sC,!&RP34!,|z'@|!s8,O!&vx5!sP-}eQ@}!#4W$Q!&vx2!&vYD!,cMWEQ!,kPR!+65+@~O7SA0!&2a'!,m/]!s+%!'@R3!/'f'!/%#-!s2+!'@k$SA!%s7/!%sC/A2O2!s}&>mO2SA3O3SA4!t8-;O1SA5!&Rt$!&5y/!vTEA!&Q|&O7!&z+O!&3/$1!&3/-0O2O2SA6!&gg,ZQA2!u'&7QA5O2SA!%v]%Rf2QA7!#6~/!&zR04dp+04e!#<q%!tV$!'?,&A8!z0%!#:T&c!sp&!'>k~!'>k:@s!'>k+@q!#<L&0Q@d!x+$!'aU&@gQ@p!#=c%!#=C/@>Q@ff6p!#=C+!-mH%TQ5QO1SA9O2!}L&!t#&fO1O1QA9!#AC%DQA9!sW$_!w>,@Qf0!#=q$!+5E'4RQ@!4,z$5o!#H6%!+Tj0@\QA9!s[%R!s[+QQ@!#5g%oQ1rQ>cQ@Y!s}%3SA:Q9FQ>c!u>%>c!sn$S!&I6$Y!t1&bSA;p+04KQ@Of0O6!sJ%Q@OO1SA<!sN$!#?K9f!#?K1!'4E'A=!#?K;f!sR-!#?K-f!#?K5SO4SA>QA=g032^SA?Q<0!#H1/O!#G2/1SA@O!#?p&;~QA!1a[$!#@2$hO!#@20hO1O2SAA!#@58!'/t'ABQ!#@8-[!#@89!'-R&!#?@0SAC!#@;+!#=>'ADQ!#@>-o!sy1@x!sj3E!#@/'!#<x'SAF!#@21!#<N$!#@22!#<d'O2!t#$!&?C'AG!#@5'!#=0+AH!#@8752!sG+I!x\%AI!uc0SAJ!#@;'!sS-K!#@>75!'@,&SAL!#4D$AL!&gP0AM!#@A'!sS-N!#@D5!&p6&!&gP-AO!#@G+!&pV'AP!#@J5!&os&!s5,!sk,Q!#@J/!&pE'AReSASQAR!#@M+!#H#'AT!#@P2dO!#@P6d!wY-|!wY/U!#@D+!#=?'AV!#@G8!'=t&SAW!wY&W!wY2X!#@J+!sS,Y!#@M8!}n,Z!wY&Z!wY2[!#@P+!sS,\!#@S5g!wY7]!#@V+!'>h'A^!#@Y5!'={'!s5+!sk,_!#@Y/!&pT'A`eSAaQA`p-0!#@Y3!&R2%!'89`!#=k$iO2SAbQ!-b@'1YO2SAc!&Kc2!&Ql92O6SAd!#=SA!&JW$RQ>i!t+$f1!#<d,?f0Q7MfEO2SA!#<1$@Q7M!#<;~B212Pi375cstr0pB213!-R/$!#<J/i383NBS!sE$!&M?$aQ5wQA:O1SAfeQAf!'&c$4Xp!0o<%4WQ@!#Sj$p+03bf2Q@Og033CSAg!x~&2Zp+04!3k<,SAh!{h$\p!#Gi%2_O2SAiQ2Y!#;9&JQ@O!'M0%!s7%K!s73M!s73O!s7%7MO!#]p%QAhQ!tS'!tP&!tK$j!s9/!,-9'SAk!ss-jQ@D!t+0A!s73C!s73D!s7%!tN/j!tN$!&_@+4VO!&KL%4!+9_%TO2SAlQ!'-l&!s@+SAm!t%-_Q@<!t:/!#^[+`!#_4$An!sH2@;!s73<!s7%!tm/l!tm%p+04!'4M$SAoQ!-UW&4VO2SAp!sh-UQ@8!tT9!$gf%Aq!sH<X!#k?$Ar!sH2@8!s7%!te/oQ5J!sE'K!#a|5pf`!#vY&As!t=9!$r>%AtQAsO3SAu!sK7N!tb&v!sK&w!sK,As!s:&x!th$SAyO2SAzO2Q5JQAuQAz!s/$wQAyQ5KQ!sM$Q5g!sa%O2!#fc'A{!|S$IQApQ!s2'p+01KO6SA|!s6$JQAmQ!s2'!sB+}!s6$KQAkQ!s2'p+02BO6SA~!s6$LQAiQ!s2'p+02E!,Vq$!{q&PO3eO2p+01Zf0!'3w0!#D:$B0QA<!#7B'!57N%!zi-T!zi+!+yj$B1QB!1]@%D!s%1!&eA1{Q>JO3SB2Q!-}|68{Q8G!-Hf5SB!&e39Sf2!&cS,B!+eW,Xf3!&dT/B5!#RHv!&y{'Ab!-q@%!-C`$8O2SB6!#O]G!si%B6!-F|&:O2SB7O3SB!#Rw1B9!&_Ka!'lK$B8!sw+!-uCa!u/+h!#RF%!&_p'B;!#Tme=E!#<m%A9!#SP'E!vqH!u_%=!t],<!'nZ&!&a?XQ!{;2!|='f0Q>iO2!$x-$!s7$3f4O2f0O2SB!&u}$!-8t$4f5O2O2SB>Q1RQ>sf3O2SB?!}-,>w!u\$!$`s$Rf5Q>wO2SB@O!&vU8!&^b=f0!#9:+!#9&+!#<r&4Uf^!#l&$Jp+04LO!-gn$@i392X1pB2139i3:2D!s2%:!#SQ%!#RG$!/]F$BAf0O6Q!,$,64!#QZ$!#i{&BBQ@\QBAO3ei3;2SZ!sz$;!#T/%iQ@o!#T/7bQ@hf2p!#T/6RO1SBC!#T/2hO1O1QBC!#T/'BC!sW$!#T/-R!#T/7!3#7$!#T/:]QBC!#T/5!4EW$!#T/+W!s}%3SBD!#T/-!#So'M!#So-MO1SBE!#So5A>QA=Q!#RU28!#}D0O1SBFO!#RU,BF!#RU1!#RC1ABQACQADQAEQAFQAGQAHQAJQAKQAMQANQAOQAPQAQQ!#LY$ATQAUQAVQAXQAYQA[QA\QA]QA^QA_Q!#HJ~!#HJ&gO2SBGQ6{Q!#H?4!#G|Lg!#G|5Q!#Gs~!#Gs2p!#Gj9p!#Gc1BDO1SBHeQBH!#Gc6!{h$!#Gc+MQAgQAhQ!#G42M!#G42M!#G42M!#G42M!#G46AjQ!#Fg2C!#Fg2C!#Fg2C!#Fg2C!#Fg6AlQ!#F42;!s_/An!s72@;!s73<!s7%!#E{3AoQ!#Ea1Ar!t%0q!s73r!s72@8!s7%!#E?<Av!sg0t!s7$SBI!s:-v!s:&J!s:-s!s_%7MO2SBKO2SBL!#DU$BIQBLQ5KQBJQBK!#DL&v!#DL&SBM!#DJ+!s2'!#D-&BN!#DJ+!s2'!sB+O!#DJ+!s2'!#DJ&BP!#DJ+!s2'!#DJ1M!#DJAMO1SBQQBE!#DJ4B1QBQ!#D16!#CB,!#Bc~7BQBG!#>e$!#BX+!#AjF!#A=D!#@]pBC!#@]4!#@0~g!#@0%B=O2QB>Q!#?^1BC!#?^%!#?TwZ!#?T8<2X2pB213<i3=2D!s2%=!#?T-!#;J-G!#;J0O1SBR!#?k&BBQ@]QBRO3ep!#?E&!#?<6cQ@n!tZ%!#?<3SO1SBS!#?<2n!#?<$S!#?<+SQ!#?<2S!#?<7S!#?<>?~QBS!#?<4?~!#?<1!u-$SO3SBT!#?<7K!#?<-KO1SBU!#?<K:!vp3SBV!#?</V!#?<~!#?<~!#?<:dO2SBW!#?<bd!#?<~!#?<oTO1SBXeQBX!#?<6Kp!#?</K!#?<9K!#?<2K!#?<2K!#?<2K!#?<IA!#?<2A!#?<2A!#?<2A!#?<HAn!#?<1!s71@;!s73<!s7%!#?<Fq!#?<2q!#?<2q!#?<2q!#?<@t!#?<2tO3SBY!s:-v!sK3s!s7%!s{%SBZO2Q5KQBYQBZ!#?,&t!#?,$SB[!#?',[!#?'1\!#?',\!#?'1]!#?',]!#?'1^!#?',^!#?'7K!#?'AKO1SB_QBU!#?'8_!#?'~!#?'EW!#?'~!#?'kS!#?'~!#?'4d!#?'AS!#?'~V!#?'8>2X!uT$3>i3?2D!s2%?!#?'8:!%/[11O1SB`!#?',?~QB`!#?',!+D>%3@3INs!s;$@!+DS&!s$=i3A2J!&|x$Ai3B2J2!s2$B!+DmC3C2J!&}<$C!'59C3D2S!w~$3D!sR'1!sR<E2EQ!sR$E!sRC!s+$x!tL7!+Em3y!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!sLH1!sLH2!sLH3!sLCi3F4LA0'!sT$F!sTEG2F!'+R$G!yjEH2F!zv%H!sREI2F!{>%I!sREJ2F!{>%J!sR=Q9uQ:YQ;4g033_p,!,nV'!,n1$!,d5%;<p!0[:%!+L/%g035<SBaQ1Kg035]!s_$Q:XO2SBbQ;;Q1N!'yT$!'C=,9_!#52%;;O3SBc!'G+%!+$a$!07IK8TO1SBdO!$=y<BeQB!1Xm%1RQ9o!tD0fQ5!4^-&YQ1RQBfg037!6NI$Q1Zg038E!t\62MQ5!'9L'SBg!s1&2!t8$!sv49QSBh!sy'QBhQ>m!sQ,!sN-:cSBi!sN,i!sN/!s$'SBjQ1`Q1F!s%$_!+KZ':!5rT&RQ1[!+%,$!v~+@!0J$$!us/@O3!#>A$!$9J$Sf!069$Bk!t4%!yI$dSBlO2SBm!#Xu%jQB!%9[$FQBlp+03!$\9$!+J~&AQ:!+5&+1[p!0$F%!wB%RQBf!#ta'!0$^$S!s0&O2SB!$Rw$BofF!#MJ0!,h$2!,gn1;EQ;FQ;GQ;IQ;JQ;KQ;LQ;NQ;OQ;QQ;RQ;SQ;TQ;UQ!,b%$;XQ;YQ;ZQ;\Q;]Q;_Q;`Q;aQ;bQ;cQ;eQ;d!#<g0!+@'7!#u1$]O4!#L|_!+`,1B6O3!#p2'p!#@OB!+@8,!'Z$9>RQBp!#?j$!#?hR!uy1Rf2Q1Zf0!/RC$Q=G!xP%f!#py&f4Q1Zf!/_9$2!#?W3!#?Q7!#?K&!,Q;'p!,CN$[!s:-Ip+03KO!/Yv$@!yl0!,}B%!,P|-!yp+!#{S'!,v?$O!$F8~!$F8=BoeO4!-E%&3<3SBqQ1KQBbO2!,Pl'ZQ;3p+02K!s4$[Q;2p+02G!s4$^Q;1p+02C!s4$_Q;0p+02?!s4$`Q:~p,8LR_FRAM!08A1!,|A7p+02;Q1DQ2Yg03<TSBrp+030f0!#4-$Brg03=eSBs!w;%1!s?$!w9$g03?8SBtf!/[,&g03@LSBu!#4>&p+03>g03A`SBvf1O1!#Z@$f1Q1Dg03B_SBw!#tL4!0:>%!#tL'xf!%9w%2gSByQ9uQ5w!tO%!sN$f1O2Q9CO2O1SBzQ5o!u+%p!+]{$O2SB{!s8%Q!u9%L!,OW$!yL&Bt!s3$5Of1Q!u/'SB|!t10Cf2!sI%!uG$B!sK$1SB}f0!t6&!+I<$B~!#6{6p+0!6$D'!#6}&f4!sv%4Q!#6R1C0!tG0E!sO+p!-/t$!tG$C1f0!t256!t236!sa%6!t2&SC!s'$3!s],!xs$7O3SC4!s`,1O1!'s\$Of7!#8S%!21q$f1O1O2SC!#{g$C6!tw0I!/5I$Of8p!+Fo&!-h@$!t7$3p+039O3SC7!t7,4O1f:!s[%:Q7a!s|%8f?f5!+cg/`O!$iY&>bp+03;O3SC9f5!$h%+5!sP,!$h1'5QC9!$iY'!s_&!sZ1>b!sS,!s~+:f1!+cz15fSO3eSC;f>!tg'p!'E6&!sx1!s=$O3Q!sk+2f;f0O5Q!-oQ$;p!+FF$!vO&Kf!/e0$!+;%8_!+;%1!,DK'C<!+;%;_!sR-!+;%-!2L]$!+;%0LO4QC<!#<%%`O!+:~0!+:H%!+:{6!,rL&Q!$MU,!,}[$!,LB,6O2SC=!#89-!+^O+!$DX'C>Q!$MF,3gO!$NA3!s>$!+4_'C?!$MX1C@!+^U+!$Df'CA!+^X2!+6</=:O2QC?!$Hn,CB!+^L+!t:,C!$Hn/=;!wQ%=;!$H\0CD!+^=+!+5a'CE!,M-8!+54'CF!v]%CF!$H\0CG!+^U+!sS,H!$Gv+8v!$HM-CI!+^I+!+5R'CJ!sU,<R!sD&!+5C-CK!+^=/!$j\'CLeSCMQCL!+:0+!$S3'CN!+:02!-$b/=@O!+9y,!+[r'CO!w+/P!+9y+!sH,!,QF0=A!w+&A!w+2R!+9g+!+[k'CS!+9g8!,Nj'C!$^[%CT!w+2U!+9g+!sS,V!vU-_!w+0W!+9X+!}:,X!sU-b!sD&!-$D-CY!+9I/!+D@'CZeSC[QCZQ!#DrA!+]m$!#DrE!$f2Y7;!$c1J!//j%!#]P&!#_E-!07S7!#EG=!tcF!/N:+C\O7O6SC]!#EwNSC^!vx,!/#G%!#@;$Rf2!/#>$!z-%f1!#=g'!#F7%!/~R&!#Eq:SC_!#<T$`fPp+03afDO!tV%@!#;N/`fO!t#%O!yI%!#=G%`!#E=~!#E=9!s+$fi3K2HrpB013Ki3L2Hb!s2$L!#U;'!+{B>^!sL7!#Wa,2f0!+wC$!#B:'MO!vy%!#B:'!w-'!#B:+Ca!sX0NO1f3O2SCb!s[,!/ka$f3!s[&SCcQC1f0!s[,O!#Ay$SCd!#RM7!sK%QO1O3QC!#B;,e!wr0G!#AX'p+03F!#@B+!sr6S!#?B$!#B=-!#A#&!#CI'SCf!#B:,!s_&!-?n$Cg!#B?0!/Oh$f9Q!#B+&h!th0K!#AO'p!+vH$!#B+0!t%&V!t%%i!#B10<!s`%<!#B1'jg03Ce!#@-$Xf!sY$k!#@B-XO3SClfBf6!#BV/cO!#BV&?<p+03>O3SCmf6!#A$+6!sP,!#B%'6QCm!#BV'!s_&f6!%,1+6Q?<!sS,!s~+n!#B81Y!t60!uc%!s\0YO3SCo!,$0+!#C8,6fVO3eSCpfA!uI'!sX$!tZ-CoQCn!sc&2f>f1!#C+'>p!yt$!#C+&Nf!,;5$Cq!,;2~!,;2FQC^Q!#42&cfSp+03d!#429cf!,fG$f!s4$b!yT%!#4/~!#4/?pB213!#df$K!#4%s!#38'!#Mf+!#38%r!#H$9X!#H$1!,l@'Cs!#H$;X!sR-!#H$-X!#H$5EO4SCtQCs!y4&YO!#H'0Y!#M[$u!#H-8!0VG'Cv!#H1/L!#GE06<!#G32w!#H1+!%%S'!#H--!+\l17uO2SCx!sj/!#Gt+!%%L'!#Gq1bO!,#K6b!sT&O2!s|$!%'3/!sG0!#Ct/7!s7$OQ7\!#Ct/!#Gw+!%%Q'!#Cn-7z!uM%7z!%/38!,&N+!$mm33!1AA/!s^'4!sC3!s^+=7!sA&fO!+~y8!$jP'CyeQC!%-y+3T!v]5!s>$UO!+Zf6U!v],86!%-j5!sG+!+ZN8!,to'C!%-j%C!%-j9!sP+!vo08!/b_%8!0]F:W!vo8!sA$X!vo:!sC1!vo,=!sA&YO!+~@8!,%g'C{eQC{!+B{TB!/Z7+!/~4,SC!/Za4z!+CV,MO3SC}!$\y'!/[3B8{!-E%$C~!t0+!s[&C|!$]_-O3SD0O3SD1!$]f7!+C?8!+B#&!$]d+!$]}'>O!/Z-4!+Cp9SD2O4O4SD3!+[8~!+[8:8U!+[$3D4!#i$B!+C=E!0X%[!#qV'!1Jv%!%2/<16Q6vO1SD5!#s5:O1O1SD6O2SD7!$]=M!#LL$!%3f7!tc+!s;52MQ7=!tJ38!s,%9!s<1:O2SD;!#Nc5!#PEO8ZQ@~!sdE!/\c~!/\cp9!+EBaBQ!/x_-!sr`!/xN%!+G&3C]!+E[4SD<O!+Ed~!+EdG>SQ>!,$m&D6!#NQ+D!7?~$2Y!$cE$5TO2SD=Q!%9?$!#SS$>CQ>DQ>XQ>YQ!+DS$;Q!+[p&!&<$%RQ>F!/\M&8rQ8u!#T26!s+PSD>!sA8!+DTg!#?+'!%Hn'D?!s8-!-GN$n!+Df/<U!#:v%[O!#s{&!1`Y$3YfIp+03Z!+Da%NfOf\fnfrfvp!,Il&!/+4$!+DX'!#IT-Y!/ua$O!/Uw$X!#IT~!#IT?!tc0Ff5!tc%!/3}$!tc%SD@e!#Hz+!+E5:0!/[~?!$82$!#s'7!1->$!#s'&DAf1O2SDBeg03E?SDCQ1=Q!#s{$O2g03EiSDDf!#WT${QB|!#B''!#WI+58Q!1\y$1<O1SDEO2SD!7C8$0Q!#r:'C0!s`,!#K<'!sM%SDG!#V=$!#ps$C4QC6!sS,!#V-'!sz+C7QC8!,:`-Q!#O?$P!,:`$[QC;O7Q!,:I$=IQ=J!ss,!1+k$f=!ss,=KQ!,78$=NQ=P!sP,!#e,$fA!sP-QQ!,4<$=TQ=V!sP,E!sP%E!sP-WQ!,1~$=[Q=\!sP,!%8@$fI!sP-]Q=_!#N19o!#N11!%;:'DH!#N1;o!sR-!#N1-o!#N15\O4QDH!$Q{%!+bc%!%=h'0!#o3<!#K%'!#N$-c!#nG4!s>$!%6,'DI!#N:0Q!11a$!yD%JQ!11V'D!vm%!s1$F!#Nm1DK!10q%!11A$DE!11A+!|?%SDL!11;/!sh0!sF$M!%?&+9!u>2!s;'O!%X?6!,;\&SDN!u>3!%X?&!,$`'!%X?1!sa$!%X?3!sw'O2QDN!%X?6!sG'!%X?8!,<t&SD!#dg$QDO!#L/4!sP0!%X?8=!sn+!-n=%DP!#P28!sP+!#P244>!sk+Q!#P56!sF+!%>v44!,<M&SDR!s8,!#PG6!sP-SeQDS!#PG+m!w>5!s>$nO!#PG6n!w>,!zc+!#:<+T!#PY6n!wP;[!}M1!+[]%DU!wP5!sP0!%>v8!%Ee'DV!wP&V!#Pk840!wP8!sA$!%EU'DW!#Pn6!sF+!%>m5!%EB'DX!s8,!#Q$6!sP-YeQDYQ!#AG@!s%&!-n=6<CO2SDZ!s:1BO2QC}!#Q>+D[!#Q><B!0,_%!sP&\!sP&!s/,[!s/4!sJ8!+m}0!s$'!#Q878I!0O{'8Kf<Q=C!#P~/8M!sE,Nf<!+lKK!0'o^!#H[@!0D&$!#8Z$DO2!#L[K!#He@VQ6!-lj,!sr`!0Gp%!0+wa96Q!0MZ]>AQ79!sd\!$Y-F5!%4,&UO2O3SD]Q!%`PS5!x&i!w6%!st+!#Q%~!#Q%L!u$AwQ6{QD]!z+g74Q!0UPO!xII!%7G&4!s}4!#YvVjQ!%c[MBQ7;g03G1Q!#ZY'59O2Q1=!#\:+7SD^!#S64!s$,!,0_~012VSD!$Le&!s%A!0JB$8jQ1Rf7!#4]$!#e>$k!#I}%!,0k&1_!+pn$!#Jh'1Z!+p|%D!4q{$2YQ7ZQ>B!#S]'8oQ8pQ!0I>$?!#S]$8pQ!#SW$@!sx'Q2X!sk%aQ5Of>!#Hv%!#Cu-!s+n!#Sh`!0IA%SDbf0!#Bh+G!#=1'cQ1S!,-d$!,-k%!sF+!+qd$GO!,0T7!sg'p!'g_&!#?[&!1\['44O1fbf<fEfGfSfWfgfhfup!3sQ&Lp!3X>%!'da$ip+03j!003'!w++a!x#%a!w%&!%T&~!%T&%!0}o%5!$|9$Mi3!0}o%5!$dE$!sT%!00k4oi3O2Q!$[m$O!$ZmB!s+$p!sLHr!sLH!+qZCp!#xox!$,C$CbQCcQDGf0Q!$+`'Ce!x3,6O2SDdQ5Of6!#R1+1FQ!$'W$CgQCh!sS,!$EJ'!#Tv+iQCjQCkQCl!#T|-TfVp+03Sf6p+02^QCp!,h_0!0}],3Q!,h\-!,g1%_!#FX-!,g7'Q2!,fZ2!sU,!$Qa%!sR%!s?&SD!,hl6D!,hl2!1bQ'O2!#3K-@!uc%@!uc,!tt+!,gy'=NQ=P!u#5;!u#<;!u#/!1dB61!,_d2;!tl,!tj,D!tj%D!wy-!tM-=!tM3=TQ=V!sf-Q1S!,dR&!vY-?!vY%!s?$SDf!vY7f!tk2?!tk'!ti,!#`1&!ti-!tA'A!vU+[Q=\!tL2!1+O$!,ce$SDg!tL7g!tL2!sR$!tJ/L!tJ%L!tJ0=!w,7=a!sr2!,a>&!%r782!%r71!#MU+h!%r7;2!sR-!%r7-2O!#Zf4_O4QDh!#Zf%3O!#Zf0!--M$!#Zf7!-#l'!w&&!s;'O!#Zf6!$Ia'Di!#XN1DJQDKQDLQ!#YR-<!t&2!s;'O!#YR6!#V=+j!#YR:!#V{+!#YR0!sa$!#U:&DQO2QDj!#YC6!#W$+!#Tq,D!-q/%D!-q/0!#Y1+!#Vq&!#Y18@!u,+k!u_%Dk!#Y19!sP'!#Y15A!|}/!s^'4!sC3!s^+>!/+f%4B!#Xt9!,G+'DleQDl!%pi+0!v`5!#Uh+!v`+WO!&2%,!%uF+!#Xb3!#VG,!vo/X!vo&X!vo5!#V8/!#XP8!%tN'Dm!vo&m!#XP93!vo8!#@6+\!$&=8!sC,!#XM4!%tE'Dn!s8,!#XM7!sP,oeQDoQD_Q!#Bc0!1d-'!,L/&[!,L6,J!#B`'J!#B`8!sd'p!'z&&!tF'!1um'47O1fe!#B`'Xfjfkfxp!,5J%1Op!3t&%!+B1$lp+03m!#B`4d!wr$fd!#B`~!#B`-pB213!s>$!#BJ<!#BD~!#BD`!$<;}!$;z2!$:e2!$:S1CvQCw!#6t7!$8A+!#6t,!/'D%!$9y+z!#6b9!#lF+!$9v1!%|h3!s<,!{l$pO2!s|$!#6t3!$8e,!-:F6!#m1+q!#3=%q!#3=4!sP0!#3=/=7!u_%=7!$:39fO!#3'6!sA$!$^M'Dr!$:67g!sa4;!uJ'h!$:69!#;g+seQDs!#hm+V!vu5!s>$WO!#hm6!182'DtO2Q8;!#h^6W!vu1<KQ5OQ<J!v[5!sT$X!v[8!,[j%==!$9w9!1tu8!sA$!-;''Du!$9z7!1ts4=?!sA&[!$9z9!$^3'DveQDv!vC$!$Z@2RQ1D!#zJ$w!$6^C!#YkU!$3_%!#YkMQ!$2X6D^!#YDB!uS$!{s$D6f!1M~'!$+M%!#7D'!}j$Of1!#7D%SD!$Dc+126f0fKfFO!1QN$!#7z,J!s\%J!#7z~!#7zL!tf,!$$t&!tf,!$$m`O2O6O!$V]$!s+%[f0O9Q9uQ:aQ:!{|$!&V<&3DQ23!%:F$g03GTQ>pQ1?!&#_'!&`j/SDy!&[a0!0+k$23!sU$8O1SDzO2SD!'Kb&2C!&]3$g03HYSD|Q1!/sP0!&]H,!sQ-IfSD}!sQ9!&]j,!tV:!|3$!'EC'!&^[&2?g03K3SE0g03L@SE1Q:f!#Mu%!3t41!&lM/g03MRSE2g03N1SE3Q1@f0O2SE4g03NQSE5Q!-jfU!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%E<x!%kA0!s$~!s$~!s$OSE6!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1SE7!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$KSE8QE3QE0QE1Q:NO1SE9!%vi$!%[<+EQ24!%[1&|QE8Q1mQ1@Q9IQ1DQ1@!%]a$O1SE:QE9O4f0O!-E_1O2i3P4restpB01!0hN$O2Q:Kp!6$R$!t7'FQ23Q!%^;3GQ!%^$3Q!%]{1I!%]{7Q!%]v1I!%]vCGQ!%]k6!v<&!2Si1IO4SE;!%]tEQE2QE4QE5Q!w2/!st2JO4O1SE<!wB3H!wBBE:QE<!w:9!w20!u\/H!voEJ!voHJ!voDH!vo=<!vWiK!vW%=!vW3I!vWF=!vWC!2[-8!/kl$O7!2$d-J!vrEL!vrHL!vrDK!zcNMO4SE>!zckN!w2%?!w23L!w2F?!w2D!uZ/L!uZ=?!uBiO!uB%@!uB3M!uBF@!uBA!yL9!/r&%!yL0N!x9NPO4!x6kR!ur%A!ur3P!urFA!urB!t]VS!t]%B!t]3Q!t]FB!t]?!wO9!/lF%7!-Na-!tuGU!tu%C!tu3S!tuFC!tu9!tL-3Q1@f1O2!tSBV!tS%D!tS3T!tSFDO4f1!tS3!vB9!/f6%7!&B4$!tn+3!tnDX!zd+!tk-W!tkF!sp4Y!7B8$f4!u$4!260-W!#>q7W!#74DZ!#74GZ!#744SEEO4SEF!t?3!~#LZ!x1%G!~&3SEHO4SEI!|QW[!sz%J!w@3X!w@FJO4SEK!|T=SELO2SEMO2SEN!28O=!1e9$!&}$&E!tN%!wj-fAp!}4'O!+LY/23!1eM&!8Dq%!st$O2!'#D%SQ!6Fq$SEP!287<!,9,1!'B>+EQ!&y\;f!sR-!&y\-!,9,51SO4SERQEQQ5b!{y07O2SES!weB\!{|%SETO2SEUO!3-6%Q;~QESO1SEVg03NhSEWQ2Xg03OESEXQ1Y!sG$TO1SEY!xH%SEZQ5eQE!+A-$rQE2O1Q;~!su%O1!te$2g03Ob!t0+f1!sI$f0O1!tF%E!+3m$3g03P?!&8%$O3i3Q1y!x^$QpB012eSE[QESQEV!v9&EVO2QEU!x]%Q!tw$QEX!se&2i3R1m!se$R!se$wSE\Q1YQEYO2g03PbSE]!tk%!u2'D!'wj$QHSE^Q;~!s%&E\g03QhSE_!zk$Y!+T+&YO2SE`QETQE!s:'!v1$BO<f3O4SEaQEZ!&9c%!,=+13!,=+$EbQA?!wg<^O4SE!126$EdO1SEe!si&;~QEd!s>%f!sg&1@f:O2SEgO1SEh!sN-g!sN%ig03ROSEj!vA%!x5'!tH:`!#6/%!sa$kO2SEl!|$$!&Ug&EkO!+Vo&!w;&!sK$mQEk!5SJ,E!&I&$!sO'!96b$!|C%n!ws+!tXBa!#3J$o!t[%O2SEp!{z$!&N36!'iD'EqQ!&N6-!'s4$!&=<'<e!&=<0SEr!&Ms+!&GN'Es!&>$-!&OR&!&Mv3!&F/'Et!s|3u!&My+!,=6'Ev!&M|2!sg$!'$P3!s},wO2QEt!&:I+SEx!&N9+!sM,y!&:O%=mQ5OQ=l!&:O/SEz!&N7+!1-D'E{!&:U0rO!&:U$r!&:U/SE|!&N'+!1-/'E}!&9x+<o!&:I,SE~!&Mz+!1,z'F0!'$,5!1,Z'F1!s8,!sn+F2!&N:/!sS,3eSF4QF3!&>D+!&?X'F5!&>G2hO!&>G6!&?6&O2QDi!vy-F6!&>G+!&?Z'F7!'r20!54p%=!54p0SF8!&>U+!'vt'F9!w%0>!&k9%>2!w%1F:!&>[+!'vt'F;!&>^5!,a?'!w8-F<!&>^+!'vd'F=!&NF4!'vS+F>!s8,!sn,?!&>v/!sS,@eSFAQF@!#5y&!,Y=S!,Wwh!'K13!s%%!'JV1FBO2SFC!sU-!&:%$!,W3TFC!&?i'!,W3O!,Vr-F!6?,+2SFD!,Vl+FBO!&od-!,Vl0!&Pf%faO3SF!&?1$!,Vl&FD!wb%!#?n&k!sp&!&?up!&?o5i3S3z!4k@$3Si3T3H!s3&Ti3U5cstr!,&T$U!s+$!+`u%i3V4LRs!,B3$V!s:$!&@N&EP!,WQ+EO!#BM%<0QD!9/1$!,WQ&EFQEN!#Cd%!#CD/D{QEEf=p!#CD8D{Q;~!4Ym$FF!#CB4D{O2O2SFG!#CB3!#B,$!#=P2EbQEeQEfQEhQEiQElQEnQ!#:$4EqQErQEsQEuQEvQExQEyQEzQE{QE|QE}QE~QF0QF2Q!#4p$F5QF6QF7QF8QF9QF:QF;QF<QF=QF?Q!}&~!}&L!s+$!|\+DzO2SFHO3SFIQA3!|bWI!|be!|e%!tZ%J!,`^$FK!|h-J!|h9Q!|X3K!|X4J!|X~!|X,!s+$!+il$Tp!|A4p!|95FG!|90!{B%<0QEE!|91IQEM!|98~QEHf9!|9;~Q!|18~!|1%L!|1~!|1~!|1~!|1;hO3SFM!{~ZM!{~k!#=I$N!{~&O!{~-N!{~JO!{~4N!{~~!{~_L!{~1~!{~'H!{~,!-6Z$ELf5Q!-1<$!#S&'5!#[}2!#XJ$!#[hQGO4f5!#WK0SFPO4f1QE`!#SW+<0QFPO1O1Q1YO3!#WT;U!}<%!#WT%FQp!'}{&!#Y%9EKf6!tK3R!+FB$!sb$P!+~<%1!'D7$!+~<,24f!+~<$3V!xX+UQ24O2O!+~<;24!,jj$+03U!s[+T!s[&SFS!#XW<g!#XW1!#I$+T!#XW;g!sR-!#XW-g!#XW5TO4QFT!#XT28O2SFU!#XTA]!#XT%FVO2SFW!#XT-FUO1SFX!#Qa2FVO1SF!#XJ&F!#XJA[QFUQFX!u9&FXO2QFWQ!#W/$FYO2Q!#W&6Q!#V}0Q!#Vx'E`QFVQF!#Vm&F!#Vm&4O4QF!#75&iO!#Vj0!63k$!#Vg=_O4SF[!u}%\O!,&&,F\!sa-1@f;O2SF]!sH0]!sH'!+np-!|:9oO4f<!#`_11SF^!sv0!5$k$!#WNIb!#WN,F_!'#'%!#WK&!s7$!#WK-F_O2SF`QF_!#WK,F_!#WK-F`!#WK'!#WHJc!tR,O!x0$!#WB7!+#g'!#W?-a!#W?1!&}93s!#U>1Q!#W9-5!sd'=s!s\1v!#U@1!#Vq27O!#Vq6!#U2&O2Q=rO!&}~5!'1d'!#Rm-<p!~6%<p!#Rm/!#Vm+!#UZ&!#Rg/F!#:4$QF1!&}l9!'[F'!&}l4!1qH/!s^'4!sC3!s^+DN!sA&;O!&}l8!'\+'FaeQFa!#VU+i!v]5!#TP+!#VR3j!v],>2O!&mp5j!v]7>!&f<$Q>5!v]5!#UG0!v]0>!v]&>!&mx9l!v]8!sA$m!v]:!sC1!v],!+bD&nO!&mu8!'Z>'FbeQFbQ1!#Uz~!#UzZ!'z,4!--`=FcO2SFdQAc!#COVd!#V3ec!#h&$Fe!#CD,cO!#V-=np+03ofcO!t5%!#CQ'e!wh%!#=B&m!sm&!#CQ~!#CQ3i3W5cstr!'Cb$Wp!#C`GSe!,%@-F!8WJ$Ff!,%%&FQQ24QFfO3eO:i3X3SZ!vy$3X!,$]+!v}${i3Y3LR!-F\$Y!&~q&!,#+>3P!'$?6!+}jH!sr3!+}j+!,$F?~!sr=Q9uQ:bQ:|Q1!4-t'!s/-!-[]4!#F;'H!+w'8!++_78T!{s;!w>%gg03S1SFhf3Q7J!#p2$TCSFi!3g,%I!sM%jQ1Z!tD3!t>/!++F-!s5%>?O1SFk!tLAl!sz$WO1SFmO2SFnQ2Xn!&tg'0100!tc%Q!tO%Fl!3f,$g03ULSFo!tr1pO2SFqO2!sj10!sj/Fl!sC:g03VRSFr!sx/!uf<!s2216Q!6T[$!u^=s!+/n5!+1D1!s8/5;!su?O1SFt!u;2FlQF!:$j'f2!uK+WZSFu!uK36oO1SFvQ!6W+1!s%/!6?f6SFw!tD01f1O;!$%?$!#9G$2ZQDCQ1=!+uc$!ug'6!9YJ$FxO1SFy!#:<%SFz!{92F!/Fi,E7f!13L0F{!t6+>ag03XcSF|Q1@QE3!xH$pO2f0O3Q28QFpO!+Qr+FqQFm!#D0$7JQFjg03YBSF}!#J%%E!#8?$!y_+J!v@%M!s=$!#;Y&O2!s$'i3Z8bufbyte!#3|$ZO2i3[4tail!s6$[O2i3\4mode!s6$\O2i3]5flag!sW%]Q:Lp+023!~LNJQFgQ!}V,Q!}Q+!9$H$F~Q!|E>~!|E/!u_,!sa%G0O2SG1!|@>~!|@=Q!|;+!ss$QFsQ!zTIQ!zO+!s_&vQ!yo=!y=2J!sy$!x{/Q!xv/G0!xv,G0!xv-G1!xv0~Q!xq<L!v8%2!xt=!xh'!x`'!xX'!x>KK!x>&4!x>3!tI&3!x>>G3!x>0G2O2SG4!x/=G3!x/GL!x/[L!x/E!~x24O2Q!~c+!v53!xI@2!xI-2!xI/4!xI/G3!xI=M!~<A!xF9!3{\%H!#3$,2f0!xTEM!xT&6!xT3!9$`$G5!xT?5!}l9!sa&6O2SG7!xc>5!xcGN!xc[N!xcT6!xc<M!xcB6!xc-6!xc/7!xc05!xc=!9$9$G8!xfM!xGBN!xG&7!xG3!t8&9!xG?9!}u18O2SG:!x8>9!x8GO!x8J3!x83O!x8T7!x8<N!x8B8!x8-8!x8/:!x809!x8=P!}uO!}m&L!zr-2!/x\4!u4+P!xC&9!xC3!<^$$G;!xC?;!}d9!sa&<O2SG=!xR>;!xRGQ!xRJ5!xR3Q!xRT9!xR<P!xRB<!xR-<!xR/=!xR0;!xR=!#Os$G>!xUE!x69Q!x6&:!x63!t#&?!x6??!}S1>O2SG@!x#>?!x#GR!x#J6!x#3R!x#<2!x#::!x#<Q!x#B>!x#->!x#/@!x#0?!x#=S!}SG!}K&P!uX-!}K'!t{-S!x2&<!x23!47j$GA!x2?A!}B9!sa&BO2SGC!xA>A!xAGT!xAJ8!xA3T!xA<4!xA:<!xA<S!xABB!xA-B!xA/C!xA0A!xA=!4G+$GD!xD=!t_0T!w}&=!w}3!sn&E!w}?E!}11DO2SGF!wn>E!wnGU!wnJ9!wn3U!wn<5!wn:=!wn<TQ!#R711O!$Us0!x,9DO2f1!x,&D!x,/F!x,0E!x,=V!}H?!}@&T!sR-2!$`v-V!x;&?!x;3!8};$GG!x;?G!}:9!8|N+!xD;G!xDGW!xDJ;!xD3W!xD<7!xD:@!xD<W!xD34!xDG!v%+X!vd%HO2f4!xS&H!xS-!{l&HO2!#Ql/i!sd/!xg=!<98$GI!xj<!u_5A!u_<X!u_35!z}HIO2f5!uP&I!uP5I!uP:Y!uPAZ!{9=!{7&X!sP-!'|P+!u^+C!u^<[!u^38!x?P\!w:%JO2f8!um&J!um5J!um:\!umA!<$R$GK!up:!u=/\!u=39!wuHKO2f9!u-&K!u-5K!u-:]!u-A^!wu;!ws&\!sN-!#4+/^!u<3;!wSP`!vN%LO2f<!uK&L!uK5L!uK:`!uKA!;nu$GM!uN8!v|9MO2f=!tW&M!tW5M!tW:a!tWAb!v|9!vz&`!sL-!{o&!vM;c!uH%NO2f?!tt&N!tt4!sT+!,gC$!u$9d!u$A!;]<$GO!u'6!v/0O!t,:e!t,Af!v/7!v,&d!sJ-!+-]&!uN1g!uN>h!tGA!;Jq$GP!tJ4!4iN+!#aPHk!#fh:!;7F$GQ!#<d>Q!#<d8!sa&RO2SGS!#<j=Q!#<jF!ss$!#[zV!s_&!#fhMk!#F^AR!#F^,R!zm-GS!#AW/Q!w}=nO1!#aET!s-&]!/_'%!xCFj!xC&T!xC3l!w`%T!xC?T!xC9!sa&UO2SGV!xC>T!xCGl!xC[l!xCE!#<n1T!#<n;j!x]BU!x]-U!x]/V!x]0T!x]4GR!xQS!/_#8!tz-i!x@&S!x@3k!w]%W!x@?W!x@9!sa&XO2SGY!x@>W!x@Gk!x@JO!x@3k!x@TS!x@<i!x@BX!x@-X!x@/Y!x@0W!x@5U!x@K!/^^/!ti-h!x/&R!x/3!;SA$GZ!x/?Z!x/9!sa&[O2SG\!x/>Z!x/Gj!x/JN!x/3j!x/<J!x/:R!x/<h!x/B[!x/-[!x//\!x/0Z!x/5X!x/CfE!%%j/g!wv&Q!wv3!#<h%]!wv?]!#VY0PO2SG^!wg>]!wgGi!wgJM!wg3i!wg<IO;SG_!wj8Q!wj/SG`!wm0gQ!#GS1!/XT/SGaO4SGb!x2:PO!=<c$28QGP!sV%c!x5'^!x5$SGd!x8']!x85[!x83SGeO2SGfO2SGgO2SGh!%&_=dp!$GJ$!$R1$G!$[v$!x_+G_!%&_$`p+03_!$P|/FgQ;~QE6O1SGj!$Q+$!/A['3cQFgO2O2SGk!/U1<6!+IS1!$uP'Gl!+IS;6!sR-!+IS-!3:z$!$Q+0cO4SGmQGl!+IV%7O!+IV0!$ld$Gn!$J08!$rG'G!+{X&!s>+!$J3-F!7//2Gp!$J6+!+Hl'G!${8'!s>'!sj/Dk!sj3r!$JD+!+wb'Gs!$JG2@O!$JG6!+GX&O2!t#$!y+,t!$JJ+!+HN'Gu!+{j8!+Ge&SG!/U'%G!/U'0SGw!$Jb+!sS,x!$vN0I!y#$Q>IQ!$vN/Gy!$Jh+!+HC'Gz!$Jk5!35|&Q!$G4+SG{!$Jn+!sF'SG|!$z`5D!sD+}!s8,!sn,~!$K-/!sS+H0eSH1QH0!+Iw+2!sB+!+Iz33O!/;b63!wJ-m!wJ-H3!+I}+!%$Y'H4!/;b8!%#|'H!$KL%H!$KL0SH6!+J=+!sS,7!wJ0D!$E5$QDn!wJ1H8!+J1+!%$5'H9!+J456!wJ6H:!+J7+!}m+H;!+J:5!%#y'H<!s8,!sn,=!+J=/!sS,>eSH?QH>Q!$Kv~!$KvIFgO2SH@!$L++BgO1SHA!$zTWH@!$KGegQHAO2SHB!$KG,gO!$KG<!1Bn$8flO3SH!$Jj$!$KJ&HB!w?%!#7`%46!sp&!,=5~!,=5:Gk!$gW+Gi!#9X%<0QG!9K4$!$pW&G`QGhf=!s1$bQGg!#:z%!#:Z0lQGa!$pb$!#:Z6lQ;~QE7O1!#:W5lO2O2SHD!#:W3!#9B2!#901GoQGpQGqQGrQGsQGtQGuQGwQGxQGyQGzQG{QG|QG~Q!#3d$H2QH3QH4QH6QH7QH8QH9QH:QH;QH=Q!{d~!{dRlO2SH!-U1&Fm!{\YE!{\bFn!{Q-l!{Q9Q!{A2Fn!{A4l!{A~!{A@HD!{A1l!{A'a!{A1cQGf!$or$GdQGef1f0O!-Tx5^2F!vG$3^i3_2F!vY$3_!+S_F!-N-,!sL?H!$T:GI!$SlF!-Mt+!sr@Z!$U-F3[!sLH\!sLH]!sL=Q9uQ:eQ:{g03YbSHFQ1OQ!54g/!593+:dp!8av%3<!#3l/!sI,!$hm$1@Q:dO2O1SHG!#3~$!53~-!5:D,O2Q5o!3Nr%E!6B:$D!5p\0Ap+02O!,uS/!tY$W!sM,!5nx2TO1!sP,O3!sB4:WO3fK!,tC+!sA,fGO3efFf1O9SHH!uV&:l!#G6%!7ML'BnQ:i!#6:$I!sK'P!sK&BO1O2SHJQ1RQ7bQ:OO2SHK!vI3V!vI/9y!$k{$!se%!vF'A!5YU-!#gm&9}!t5&!+o'$HLQ9F!$sm&!9Hy23IO4SHMO2SHNQE2!tQ3X!%K~+!sT$D!tH+C!sH,!#S'&2wSHO!$vQ9U!$vQ1!,j2&SHP!$vQ;U!sR-!$vQ-U!#LK5BO4SHQQHP!$r\&!u_4KO4O2SHRO1SHS!#E2%;~QHR!vC%T!$t<%!6F]%!sl+E>O2SHUO1SHV!s\-!tR$SHW!#MC8!7Jw'HXQ!#MC-K!#LW0!%@8'!7IR&!#Lf1HY!+_w+!%Id'HZQ!#MR,!%Id+7!2w?/SH[!+_u+!-4,'H\!+_x2aO!+_x6!/v>'H]O2Q7q!#I%-^!+_{+!sM,_!#I%%CxQ5OQ7u!#Hg1`!+_g+!+b7&SHa!,rw0\!|E%7\!#Hg1b!+_m+!+b5&SHc!$la,p!#HX/d!+_a+!+b6'He!sU-q!sD&e!#HF-f!+_g/!+b,'HgeSHhQHg!$pu+!54\'Hi!$px2TO!$px6!,sS&SHjO2Q83!vj/k!$p~+!sM,l!vj'=Q5OQ86!vj2m!$p|+!|S,n!vj0C!,vc%C!,vc0SHo!$q&+!,s}'Hp!v;-t!vj0q!$py+!+b''Hr!%Ly,J!sD&X!vj/s!$q#/!,}4'HteSHuQHt!6smN!,s%<6L!,q|$Hv!,HB&Hw!sS&!s/9!,H#0Q!/Pq7!s+/Uf6!,qS,4!,Gp&Hf=!,q^,Hx!57@38L!sH1y!s5/!58E:Yf=!+bu%=O2SHzO4SH{f5!tO-!,sA08J!t31|f=Q6[!,IVH!7JhC!6mz;0Q8WO7SH}!,@9eB7!/SF&9O2O3SH~!,@D/SI0!t3C!#I@VB!38+$!,FjN!-?x+I1O7SI2!tfD!7J6bQ!,H0-SI3!t?D!38rC!7I`D!7I3D!7H^a!/W7%!-}?&SI4!su`!38S$!wb-!3Uwi7EO3SI!y<$H!7RD&!#PJ_!sr%!tw-7Q!6kR~!6kR2!s+$!,G#/i3`5__x1!-sI$!66$$!6PiQ!s%%!3:K'<!#;<'f=O2f9!#;$,I8!#`W%5Af:!39G$!#E6$f6f7!sR%Q!6jV-;f:O2SI9!0-Y-!7>~%RQ!6jL%!,HI$=O2SI:!s]&A!3:M$BO2SI;Q1RfA!s2%<!tp&!8sV$SI=Q!6jP$?c!3QP&8lQ1Zf@fA!t3$!tV%D`f?O2!6jR~!6jRd3`!s2$!4JM-p+03X!#Hd%!8Cd$!,uM-!-U?'I>!s8-!,uM$m!,+m/<!-jf&!3N|/!5a8+!$15$I?!5bh+!s8&@p!%NC&!%98&!#HT4!<4I$1SIA!tx,f<fEfFfMfNfSf[fmfqfup!,vF-28!6j~-!#Kf-l!#M9+!t94^!t9%!#L#$X!#L#'W!sa,O2O2SIB!#XO$!6S3~!%+s7!%[b+3Q1@Q28QHMO1O2SICg03[3SID!s8$SIEO6!uo3W!uo%IC!uW'C!uW+B!sI,!uW%F!+u{$!6lk'7cQ9|O2SIG!#P#%HNQ!#Nw2!#Mb$HSQ!#M/2HVQ!#Ld1HXQHYQHZQH[QH\QH^QH_QH`QHaQHbQHcQHdQHeQHfQ!#Gq$HiQHkQHlQHmQHnQHoQHpQHqQHrQHsQ!#DQd!,fD'!,es'!5Ux%GO2SIHQHv!#D1%6NO2SII!sf&!s/9!#DdT=!#C;/HxO4f=!sD&Hy!#CY-!#D:3H{f4!sc-!#E,&H|f6!#Ccn!#?cD!3ky%]O2SIJ!#:W'K!t$C!#DFa!3T$$B!3ia'IL!suC!#Bjf!#As~!#Ask!#F5%!#As+M!v9D!#B=C!#Ahg!y@&!|W$NQIJO3SIO!#j,1!un_7Q6{QIN!#BgI8h!veH!/vd'IP!#Bg>!#Bk~!#Bk&!#BbbI8QDd!#BA+;!6kh%1RQ7Xf6!#B;->!8@--f!=k0$I:QI;QI<QI=Q!6kX&Af!<<y$!#A_%g!3l1,AfBO2!s6$I<Q2YfM!#BH$?!#]N2!#Al~!#Als!#<A+mO1QIA!#<<$Y!#At$!#AbZ!#?y'F[!#@|$Q!5|{%!t2$!#A^-!#A;-A!#A='!#A;,!6lI$p!#A@&<p+02@O!#?E$@Q!#@K~!#@KHICQIEO6Q!#?L/!,6I:212Z!5Y2-!#m%+HGO3e!,66%hQ:zQ!#mz6f!sT':gp!9[M%!#mz2!sI+!#mz+!1wK$IR!#mz5!sT'!#mz&HHQ!#ks$HJQ!#kV/!sO$!#kV0{!#kV9!sQ'!#kV%!#kD1E;O2SIS!#k10!-\Q$!#k1>!sH'!#k1,IT!#C8~!#C8~!s%+!#C>CO!#C32U!#By&!s/8!#C3Q8L!5pR/!#`q&!#_n$>O2f?!#C3/!#`u1H!sE/!#ab-!#`r98Jf?!t&&?O2O4!#`l=Hz!t&07Q6Y!#D+j!#CLD!#a3<!0FB9AO6!#=}D!#`]D!#CSf!#^j~!#^jp!#B~~!#\f$O!#]Z8!srX6!#BeOI7!yA;BO6!#BP~!#BPLi3a5__x1!,vK$ai3b!s5$!$+g$!6kM$!#BnW!s%%!#^X'>!#^X+?O2f!,SI-!#]f$7O2!#CD+=O2!0}\$RQ1Zf7f:O2!415,7!#CF-6!#]E,9A!s@/>!s@$Da!#^e%@!sv+!84k$!$Ma$RfD!s/%!tt$D!$S/$>!st$?l!#`3,B!/_0$ZfAf!-%7'1Z!71M$!sA$!#`G'?f@!u4%fO!#D;~!#D;t3a!s+$bpB!#_58!#C=&!#D?`I?Q!#^0-!#D20!#DL-f<fC!#^LCp+02<O!$5n$@!#?-2!#^Q/Ec!#^A9!sQ'!#[h$V!#^A~!#^AO!&qD$SIWQID!s3$SIX!#^</!u/$!#^<&W!#^<7!sI'!uR%Y!#^<-!#^1'ISQ!#Aw~!#Aw}!#{V3C~!#AU'Z!#AC&!s/8!#AUK90!#?w'8L!7Hv0!4JF'>=!s?2!-oD1>!#]b792f;Q6X!#zG~!#zG$94!#?zE!#\O~!#\O~!#\OW!#[z~!#[zIB7!#[a8!#Zm:RQ!#Z@@!#>j~!7GW]:Q1ZQ99f!5%g-!#={'8!#=k%1RQ>Vf5!#<2$!-j\'4O2SI[O2Q8nQ9=!4GZ/;Q9!#>[$!7b@%I\Q1RQ8s!st&f?!#>j%fIQ!7Ft~!7Fti!#7t-mO1QIQ!#Yog!#YR0!#<C,!#YPD@!,z6'!#;U~!#;UHIWQIXO6Q!#:[/!#YKK!#XR'IR!#YK+jQ:yp+01g!s4$kQ:xp+01!63@$mQ:wp+01!63@$oQ:v!$UZ%!#Yu/2AQ:np!02y%!6VN'!&;7-AQ;~Q6F!#='&!#Ya-!9iP$SI]!$U]3!/kI~!/kI@!&';~!&';K!%v@1!-}t$!s$/SI^O2SI_QFH!$V$UI_!sS&!$^^]I^!&PM$I`!$V3+I^O!$^^<!/k7%fHO!&'#0I`!xS%!y,'R!sm&!$V@~!$V@:I]!6<t/!zz%<0Q:n!$V@/!6bG+:u!$tR/Dg03\PSIaQ!&y%&g03]fSIbg03^nSIcO!%0Z%!$td%IdO4SIe!sh-QI!1J&'oQIbQFg!sY3fO4SIgQ1_QIeQIg!|e$1W!si,FQIaQId!1O>,3GQIcQ!s_%hQ!$yh-G!sR+Ih!$tm;!~I%!$tm&I!}K$H!sd-!7R,%p!~2$!~Z/Ia!&Ru'!#c?-I!/J`$Ij!~U4!7m%~!7m%8!~U~!~UU!&+Q7!s/+!0#V&SI!%/k$Il!~t5mO2SIn!&SFXIn!~tfm!&S;$Io!~t-m!~t?!7\y%LO3SI!8Zi$!~w+o!xu%!yO'V!sp&!~w~!~w=j!~w,IiQIa!~w&I!1=k,!|M%!|,1cQIf!u^%!|,7c!|,9c!|,%q!|,~!|,~!|,~!|,$!|62I!&5P7SIrO2SIs!{pZs!{pfr!{p&t!{p-r!{p9Q!{`3t!{`4r!{`~!{`Aq!{`1c!{`'f!{`+O4i3c2U!%4B$ci3d2U!07Y$d!$i}11!&=',!#<2'e!{z$F!s4&Q:t!vk$_!/~E$`FSIuf!/~E,aZO2!7S4%Ap!#;3$bf!xa$Q1AQ1r!s=/2O1!7`E$!wk$Zp+03>!sU&!/~n'!/~6$!/}u$!$bC8T!$bC1!$YJ'Iv!$bC;T!sR-!$bC-!0Km$!$bC0AO4SIwQIv!~7&UO!&Vx0!$aK$Ix!$aK8!55J&SIyQ!$aK-!4j0%!/U0'8!$a<1Iz!$a<+!5M?'!$a9-\!sg1;P!sg1!$a>+!/pK&!$a;2^O!$a;6!/p'&O2!sy$!#Ri'!$a5'!sG'!-B28!$c7'I{!wZ%I{!$]`/!$aI+!1[0'!$aF/!&ei$Q7lQ!-B28!1Z`+!$\}&H]!$]T,!$a=+a!sO47u!sA&b!$]N+!$a7/b!u2+|eQI!8W&,P!v`5!s>$QO!$a16Q!v`-^!&S'6Q!v`1=6Q5OQ=!&R{:R!vF78!/oD$Q80Q!&R{8S!vF5j!vF3!sO$T!sO48!$`S&U!vF5!s>'!vF&}eQI}!#Y]D!/Rj,!/QRD!/PC~!/PCDBeO2SI!$]+$!1,4'J0!#:3C!/OM7!&KH-!#D;5J1O2SJ!/%G5!/I}~!/I}VBef3O2SJ3Q5Of3QJ!$0H$!/HF~!/HF'!%?#'J4!s8-!#\J$j!#\J/=!8]W,!#\J%!7oj%UfEp+03V!/HF%JfKfXfjfnfrp+!7C&%Lp+03M!/HF7U!-h~'!|=%2O!/HF~!/HF=Bz!#>#%DBe!%Gv$!'Ku$!/{#$g03bnf1!#;j0!#:U2!#:C1IyQIz!-Tx/!#Ert!#Eo1!-MRx!}g&!-MRN!}-8!-MRMBe!#A+'!{w+!-M92G!-M96F!s\%F!-M9~!-M9MDxeO2O6QBwQDA!ym&!#C8%2O2eO2Q6m!4gI$J5p+01U!#Da$O!#4,$!$:5$[!#DM+eQ9uQ:pQ:sp+03!0Ei$qQ:rg03d!#b{5!}~$TO!7=/,!-a|&!#c17!sU+EX!sX,!s=,O2SJ6!#cL5!sF,O2!#cP~!#cPI!7-gP;fQ;gO!1Fp2!$;,>!#wf$f3Q;kO4f2Q!7,NAU!7,I18Q!7+z$!}_D!s=:!7+wJE!/gk,uQ7>O3!}H'8!#=vwzQ!8\2-Q;pO!/6;f6~Q6wO3SJ7!t,1!t$`!/?7$!$7lg!$oJ+!9=`%!5-cK!s}AqQ!$UFk7>!8_u/!sr`!$UC$J7!sr3!#X2972!#zK7!#BWo!7-;Q2Q1ZQ;t!5++-Q!5+%$9!#Ij$9<f8O2SJ8!$8;%7O2SJ9!#5y$f4!$8>$!5CP$f;!s/%!s~$;!$ot$J:Q1Rf9QI9O2SJ;!6:U':f8O!$U$X!#CwT!#yG2!#7G$h!#7~-h!#7~'h!$Ln%!#B[$Q5EQ;{!#C},!7,[G!sq,!7,eG!sT%g!t^/g!sk+g!t^,!#oz-!sC0!#DM~!#DM:!#o}-!#;n'J6O3eO:g03eO!vP$p!#<k,J!sL';<p!</t%!#<d&BaQ1K!s%$_Q!0f`,f0O3SJ<!7^h,!$>K&J<g03ffSJ!$\#'QJ=!#_G$J>!0g['!'hy$O2O2i3e2ivpB013eSJ?!0l;&!#=/~!#=/G!}V<!s%&!#=20!$my%IO2SJ@!s:&IHQ;hO!/~b1!$7`+!9#W3IHQB2!$RM,!$7X-!#=|1!5Bf>!0#%%>NO4f3Q!/~H$!#=X~1!/~E1u!/~:0!#Trd!#7X:GQI1!#8sD!7Bj~!#<F,8O!'&m;2M!7<$1O1SJ!%^,+!#<tJ!/Qt~!/QtI!/{U%\!u$4!0Nq;!#mhV!t4%!#vo=!s+2!s/%!&|FAJBO2SJC!#O~G!x@%JC!#nQ'!%15'O7!$:-8!#Z>~!#Z>H2Y!#nw$5TO2QI!5A}$Q>Vf9O2Q!5Bu,JA!5D=$!/}2/9!/}2%_Q7!6#%%f:QJB!#7f+B!#7f%D!$mO$!$9Tc!#[`g;{!#=m6!#>OGT!#:V%!;kW$3Sf<fCfHfJfVfd!#>N-!'OQ&!#[I'!:D6&g!#;7+!s=%!vL'JD!#:C$2!#>;~!#>;>!ty+?!7i=,!ty-?Q!#=/&J>p!#R}$!ty$!#Ws&f!s]5QBf!s[-!0~n'eQ!0s{$J?O2O6O9O4!s$UQ9u!8-T,:Cp+01FQ9uQ:0Q:Bp+01B!s4$1Q:A!39i$:3Q:@!39i$:4Q:?!39i$:5Q:>fq!s1$6Q:=fm!s1$7Q:<fi!s1$8Q:;f!#W:$9Q::!ue$!&4x&!$02'E!yh&!yG$!&#f&<s!'&X1JEO4i3f3sc!0Xd$!=wk%!su8Z!sx-D!|s$!s}+r!s}3FO4i3g3sc!#wE$g!s}J!#5y$FxO1SJGO1SJH!t5/6J!t53IO4i3h3sc!%=X$hO!&MF0!8,;,TO1!#}i3:!#6R-J!t8,!+/X%p+!62z$!+:>1!u=L!s%%!0<,+SJK!uD/E6!uD3LO4i3i2h!vR%iO2!t8QJG!t8,M!we0w!t83NO4i3j3loc!t9$jO!&1X'!82P-!8/_$p!4~/$fa!t\6G!tY&WO1QJE!'<h$!yZ%!sQ4!7Md-!sQ,!vm9I!u[,Y!z''JF!sZ&!yb<!s\2!yR$JI!s\&!y13H!sS,!t`$!xm9T!xmI!tH3KO2QJL!tH&!x69!sY3MO2QJN!sY&!wV:!7PD$p!xi$4!#9w$!&j~$!s|+J!sy&Z!w'&!t}9!7O10!v}K!s\2!v}AK!sS,[!v}=W!v}I!tH3!v}F!sY3!v}<!t?8M!sd,]!v?M!s\2!v?A!to3!v?9X!v?I!tH3!v?F!sY3!v?9!z</!7Tv$p!+@Y$f0!sz6!7Sy1!vU6!sY4!7SE1!sY2!ud9Q!sZ,a!w-D!t/2!w-:\!w-I!tH3!w-F!sY3!w-E!7U{$p!'c#$!~D8R!sz,b!vS/!u'9T!sT,d!vMD!7VZ1!vM:_!vMI!tH3!vMF!sY3!vM:!t=8U!sb,e!u_D!t73!u_9`!u_I!tH3!u_F!sY3!u_7!y+/!%2|$p!+:v$!}48W!sx,g!uu9!sY4X!sY,h!sY5!vN0!sQ3!vN9d!vNIY!ss,i!vNJ!sY3!vNCip!$^{&e!|T:!7k#,j!us/!um0[!sK,k!um=g!umI\!ss,l!umJ!sY3!um8!u#/!sW3!u#9h!u#I]!ss,m!u#J!sY3!u#5!wl/m!u%$p!xC$4!&m:0!sm+n!u==j!u=I`!ss+40!u=J!sY3!u=6!t98a!s^,1!t9J!sY3!t93!vN-41p!&9l&m!~d:c!st,3!tOJd!sY,4!sY5!sW6e!sW,5!u$C!&kf$!uS%!}>9f!st,6!tM/!tG6h!sQ,8!tG8!sY5i!sY,9!sY5!tx/9p!&=z%45!vz$!sl/k!sl,;!sl/Q!8h6$!tB2!86:%4=O!#LY-SJO!yL;l!t,,=!#A<4SJPO2SJQ!sbH!#7j1SJRO2SJS!#3&/!uD-<!|k&SJT!|n548!|n1SJUO4SJV!tWI!y]1SJWO2SJX!s_F!wi1SJYO2SJZO2SJ[O2SJ\O2SJ]O2!&a3%JOfR!$a:;!&C9$!$a:&J^!t=$!uy&!uv+!#S-+s!?]\$!uf,_fQ!z~'3c!$1+/!se,!7Op&!1\d$!t?$!sD,O2O2SJ`!&WP<:!&WP1!6R5'Ja!&WP;:!sR-!&WP-:!$Nf5gO4SJbQJa!&E4%;O!&WP0!%,z$Jc!$Nf8!'rA'JdQ!$Nf-n!$M}0DV!$Nf1Je!&WP+!&T5'JfQ!$Ni,4B!sj1G}!sj3g!&WP+!&T;'Jh!&WP2DO!&WP6DO!$K5'G}!%q;,Ji!&WP+!sJ'SJj!&WP8E!sG+k!wi%Jk!$KU/SJl!&WP+!sS,m!/z78F!sG+!&S>%J!&S>1Jo!&Wb+!sS,!&,i-c!&,i-Jq!&WS+!08o'Jr!&WS5!$St&!s5,!sk,s!&WP/!$TF'JteSJuQJt!&WP+!&T;'Jv!&WP2!+#=3!s<,!wJ%H<!wJ/w!&WP+!&TE'Jx!&WP8!+U_'Jy!wJ&y!wJ2z!&WP+!sS,{!/zj8!+Ub'J!7&&%J!7&&0SJ}!&Wb+!sS,~!&Wb5!+#s5SK!/zs,!~#+K1!&Wb5!02m'!s5+!sk,2!&W_/!+$3'K3eSK4QK3!7Hw~!7Hw~!7Hw~!7Hwm!9QO6!$5Q~!$5Q9!7Gx@]!$4C~!$4C=!#3,$P!7ht%p+04<O!7jh0!8M^'K5!#tx$!s8$!0&05!sO,!{Q'!6yK$!s0&!{b$!sQ,f<fCfrf~p!=+J&Up!<k,%41!7H+5!s]$O!tu-;!#=4&4:!sD,O!#u/~!#u/=J`!$hl+J^!t^&<!%CO$<0QJ!&]'+!#E9$JQQJ]!#@~&PfJ!#@~%!#@^0!#?z-DEO2SK7!#@i,r!3Qm1K8!0vv$!#@i5K7Q!3G8%!#@b/K7O2O2SK9!#@[3!#?F2!#?41JdQJeQJfQJgQJhQJiQJjQJlQJmQJoQJpQJqQJrQJsQ!#9h$JvQJwQJxQJzQJ{QJ}QJ~QK0QK1QK2Q!#5Y~!#5Y~!#5Y~!#5Yr!$57@!7WR6DEO!7W8~!7W8|!u/$!$Ci~!$Ci>!#6O/DEO2QA5!#6T/!#6B9!#60v!#63-!#3E$:!t\+!#6;-K:!#64~!#64>K9!#64/K7!#6,%K8!#6,2SQJ\!#6,&RfB!#6,CJHO2SK;!#6,+6J!3W41K<!'$<$!#6,6;!%%F'!#6,/!7x[$K=!#6,~!#6,~!#6,~!#6,~!#6,~!#6,jJH!#6,~!#6,}!u/$!#6,~!#6,KJHO!3Mi$!#6,~!#6,H!#3E$>!t\+!#6,/>!#6,~!#6,?=!#6,0!7xa&K<!#6,2VQJ[!#5z6JTQJU!+v#$!#5N5JT!#5N7JT!#5N$?!#5N~!#5N~!#5N~!#5N~!#5N~!#5NkJ!#5N~!#5N~J!#5N~!#5NOJ!#5N~!#5NPJO2SK@!#5N8@!#5N~!#5N??!#5N/JT!#S\&U!#5N'Q9uQJXQJZ!#DS&Wf6!#DSDKO2SKAQ!$B_-!4|4/SKBf5!#DS:AQ!'Ea&!#DS/!%[Q$KC!#6'~!#6'~!#6'~!#6'~!#6'~!#6'kK!#6'~!#6'~K!#6'~!#6'OKO2QHA!#6'~!#6'KKO2SKD!t\+!#6'/D!#6'~!#6'?C!#DS0!%a1&KB!#DS-!#5|%Yf1!#5|DMO2SKE!#bX,w!+-R0SK!2GH%!#5|6E!tM$wO1!#6%5E!#6%$G!#6%~!#6%~!#6%~!#6%~!#6%~!#6%kM!#6%~!#6%~M!#6%~!#6%OMO!8:o$WO1SKH!#61~!#61KMO2SKIQ!t\'!#61/I!#61~!#61?G!#610E!#61&F!#61,!s$,i3k2S!'C\$k!s+$j!'D0Bi3l2SH!sR$!+fv$i!sX21!sX3!'FDBi3m3HN!2?R$m!'G?Bi3n2S!$ay$n!s+$h!tMeo2S!%^Z$!0xZ$g!sxep2S!s2$3p!s+$f!sx]g03h3p!$op$!%~m&p+!9nH%!%+D$f`!~4$!%EC&!0lM+!0l4$KJg03iLp+03V!sj&VO1f1O3Q!4HN%!%`+%Bv!%`+$p+03G!s4+O3Q!;<n%Ag03j]SKK!$:x%!sJ+3QJ5O3O1SKL!sR+Q!sM13!sM-!#3&%+03?!sh&!%a0%2Q1DQBwQIif!2`S'Q9uQB}Q!2`7$!uZ%!}9$3W!2Dl%5w!uK&Wf2!&A9$Q!2Da$!'I&$W!2E;,!sd$Iu!1ls'g03kZSKMO!sn%g03lmSKN!un&!t'&1!$q]&Df3O2Q7dO!2B>%!tZ-X!2En$!tZ,Xf3!tZ&!sM/Y!2`[&!sM'Yf!,t_$D@!#5L%!sM$[!2_v&!sM'\f7!sM$!%d:8[!%d:1!0u-'KO!%d:;[!sR-!%d:-[!$<R5HO4QKO!%1K%!,;L+!sW%!%bp%!$<L6!9Qw&Q!$<I-O!$;]0;^!#9S0!1#I8e!sp2!s;'!sp%=9!sh0!%d2'!0|y+!%d20gO!13C-rO2Q=8!%c{6!0|~+!$7`,;|!w1%;|!$7N/!%ci+!,dM&!'BE0!&kq%C?!%ci9!89W4J4!%ci7j!sO4C!9=t&kO!%ci8!,d%'KPeQKP!%ci+Y!v?5!s>$Z!v?0uO2Q=>!%cZ6Z!v?7=?!v?%=?!v?5!s\$[!v?8!2Gm$QCO!%cb9\!un4!%eR'!%ib'!%cq6]!vN5!,7_&^O!%cq8!2[1'KQeQKQ!&>SE!%8=0J@Q;i!%N{O!s+%]!;l82\!%O%$Z!s4%W!%8&D!%duD!7S3=2!%HTa8O!%5:O!#J3f!22w~!22w8!2]^PPQ!2]1$!#Ig2!%3Lw!&FBK7OQ7QQ1Rf9f2O2QJ8Q!%Jh';!%Jh$<O2QI\QJ:QJ;Q1_fCQ5Of9!;['$!210a!#J8W>!#J>3p+03_fNO!$=30!1B@'!s5,!#J7$3!$=:8!sV,!~W$`O!%3C&!<fo$3^fN!1@?%Ufafsfwf{p+03TO!#I7$!%gZ0^fMO2Q5O!8??$]O2O!%gZ'!&E5^!%`x_!y%$r!s+$J!%~51!#F33!2`,,!:Y`'f3!#Ap13!uY%3Q!#Ak'QKNf3!#Af'!sf/!#@|&!sf/!1d%'!sf04!sf%!#A=$!sf+Z!9J=$Q!2`C6!sH%\O!+6w+!2_O%!2z+'!2{r0!wp0H!sL+p+0!AW<$O1SKRf0!t48^!t45!2_y'!t4'!s\,!'gR&_!s\11!2z_-!2`W$!tb0L!'F/%!2xI$!#c$$!2`T-!s{%a!s{14O1!22;+!2`Q$fB!2{Y1cO1QCmf5!2_=+5!2_q55QCmO3!2z&$!s9'fVO3eQ1!8\u+PO3SKS!8:>+Q!t4$!vJ0e!ul5!23Z'!ul&!:ib$3K!s+$!1EI%!sl%!sz&!so$d!so0p!%{Z$!1]8+1Z!s<,!}j&R!zA%O2!8_C-WfYp+!2a^$2a!:_Z7YO4O2!:^_5gO!2cY'>p+03B!:JB$T!s'$!;ob$G!sD-!s=$!<Ry-3TQ?>O!8^3,T!sl&!2bD+!7:R$!s`6!sC$!sb4]!tP%L!:]}3!sH$!ut$;!~U$`pB!1Ij,6f0f2f1O!#9@$a!}%$SO1e!9QO$Q!2c4W!#Ht7!,Sb'!#Ht-l!#If0<U!#If1!#H|'mO!#H|8!2/7/D?O2!sj$!#H|4!2-n;!sD$!2-n'KT!yY$QKT!#Eu4!sP0!#Eu/<!4FT%<Z!#I68!2-\9!sA$1!#Eu9!sC1!$]m42!#:k02!#IT8!+5x+KUeQKU!#IT+`!vo5!s>$!'l63!s<,!$]d$<e!#Ic6a!v~1=iQ5OQ=h!vd5!sT$b!vd8j!vd&j!#I[9c!vd8!sA$d!vd:!sC1!$b&+!8g^&e!#I[9!'l#'KVeQKV!2jP-efUp+03ffFO!#Bt$!#=~0ef!yY%f!}K$dO!#=~,!%wx~!%wx?!s+$f!~U0!#>+A!#6v$!sL7!#],$i3q2HC!sr$qf!2j\&!#=\&!1G@'!#=\/!%CP$!#>-0!38e'!sP06O1O1Q!#<_$!sP'!2Fp'!sP09!sP$!#XF8]!#XF1!3'w'KW!#XF;]!sR-!#XF-]!#XF5JO4QKW!#5a%!,kR+!sW%^!#XF<!&7Q'!#XF-Q!#5^080!#XF=C>QC@QCAQCBQCCQCDQCEQCGQCHQCIQCJQCKQ!30O$CNQCPQCQQCRQCSQCUQCVQCWQCXQCYQC[QCZ!%cfJ8}QD0!#Q],!&6s~!&6sC!&6;H7!4?Z&!&5]~!&5]^!&5S&5Y!{9$!&5S~Ew!#8^%5!#Lc'5!#Lc/Et!#7A-S!s0&p+!3,|,!#LY&Vfcfufyf}p!#Aq%!&T~%!&5A'!3,y~!3,y,!#LFF3q!#LFF!1T_X!#pV$BwQBxf2O2!&6?&!#ik%2QDDf!1v=1!'#?$!#38$V!#381V!#38<I!#386I!#38&6:!#30;!'#~o!z|$!&6ySD!2f_+!&5aHKJ!&5K4HfGO!&5K3G!#8`$G!&5K~!&5KL!1Z\$QKLp!#nv&!<,I%!uP$f!%'V%q!s4$!&58'!%?}$!#qo0!&eO&eO7!%^h8i3r3AB!tc$3ri3s5BUFN!uh$3si3t5NOT!s5&ti3u5APAR!-25$ui3v3IM!uu$3vi3w2R!w>$3wi3x2R!tp%x!#v_Dy2R!%[w$y!sREz2R!#w3$z!sRE{2R!#ve${!sR?2!sR$|3Nb!wp$3|i3}1!s1%}i3~3EV!v9%~!<hn<!<tXX!=+g<!=+b$OEei402A!yo$40i412A!tf$41i423INBpB0142i434AB47!s4$3!#4MBi443AA!sa%4!sSE53ALO!sS$5!sSE62CE!sR$6!sRE73A16!sS$7!wdD483PRA!sS$8i492BD!s2$9!t4E:3HBS!sS$:!sSE;4INhb!sT$;!sTE<3RWR!sS$<!sSE=4USE!u+%=!sTE>4PW!$%[$4>!{MD4?3NTH!sS$?!sSE@3SLT!sS$@!sSEA2MF!sR$A!sREB2DI!sR$B!sREC3AUX!sS$Ci4D2S!t_%D!v721!s_5E4MEM!t5%E!sTEF2U!wg%F!sREG2UP!sR$G!sREH3ER!t#%H!sSEI3I!9Bi$4I!sSEJ3I!9C2$4!3tW2!sS6K3I!9C3$4K!sSEL3CFG!sS$L!sSEM3PAY!sS$M!sSEN2S!#3#$N!sREO8ALLOCINJ!sX$O!sXEP2L!w1%P!sREQ2P!#5-$Q!sRER2P!z4%R!sRES2P!|n%S!sRET2P!#4W$T!sREU2H!z2%U!sREV3SC!v#%V!sSEW2C!u#%W!sREX4BAN!#4H$X!sTEY2W!~p%Y!sREZ3RE!#4s$Z!sSE[1V!sQ$[!sQC!s+$0!sL7!-+I31!sLC!sF'!$4t4i4\2H!#3o$\i4]2L!vn%]i4^2!#;V%^pB0!4@=&ci4_3MI'!s?$_i4`2WM!s2$`i4a2MU!s2$ai4b1K!s1$bi4c3AO!s3%ci4d2hi!s2$di4e2lo!s2$!'6_$bi4f2cC!s8$fi4g3mC!t5%gi4h2m!s?%hi4i2!/@N$4ii4j2d!s>%ji4k3pr!sp$4ki4l2!#:~%!;Qj$dpB0134i4m3ds!#3Q$mi4n2z!s2%ni4o2pv!s2$oi4p2rw!s2$pi4q3hn!sK%qi4r3hn!sL%ri4s4slo!tX%!,|4$Ri4t1!t8$4ti4u1!yV%uo").
Qed.

  (* ------------------------------------------------------------------- *)
  (** *** STAGE E                                                         *)
  (* ------------------------------------------------------------------- *)
  Theorem u8_extra_of_name : a8_name_stmt librep hp -> a8_extra_stmt librep hp.
  Proof using LR_FRAME MALLOC TW.
    intros NAME. unfold a8_extra_stmt.
    intros F d dC m mC st cC LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc
           x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR FRM.
    pose proof K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    assert (ZPL : zlength (d_prog dC) = mv_prog_len cC) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    set (P := to_bytes (d_prog dC)) in *.
    (* ==== the model's flag ==== *)
    unfold a8_eMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (PA_model.flagD dC)); cbn; lia).
    (* ==== the machine: the extra's flag, a call (the stage's entry; ra = target_run+0x1720) ==== *)
    apply implM_prefix'. unfold a8_ms.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) cC P (ac_lo F) mC FR fc);
        [ exact V | unfold u8ro; rewrite E1; exact PAY | exact MEMI | exact PRE | exact (flag_okO hp _ _ dC cC REL WF) | exact ST
        | lia | lia | rewrite E1, <- ZPL; lia ]. }
    cbv beta. intros ms' PO. unfold dsl_flag_post in PO.
    destruct PO as (x1' & x11' & x12' & x13' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1 & ST1).
    rewrite (ret_pc_even U8_RET_F3) by (unfold U8_RET_F3; cbn; lia).
    set (dF := snd (PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    (* a8K across the call (         's a8K_callV): V's reservoir words and the 16 bytes below SPF *)
    assert (CW1 : a8_callW F [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]).
    { unfold a8_callW, P_V_OFF. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
    assert (K1 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _ AOK K MU1 WM1 CW1 MI1 ST1 V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | exact (PA_model.flagD_dinv dC DI) | exact (PA_model.flagD_mf dC PCFE) ]. }
    assert (KH1 : forall A0 cs, rw_cells psegs mC A0 cs -> 0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m1 A0 cs).
    { intros A0 cs RC H1 H2. eapply rw_cells_transport; [exact RC| exact MU1| exact WM1|]. cbn [disjoint_from].
      split; [left; lia|]. split; [left; lia|]. split; [left; lia| exact I]. }
    assert (STR1 : a8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
    { eapply a8_struct_keepO; [exact HBS| exact STR|]. intros A0 cs RC H1 H2. apply KH1; [exact RC| lia| lia]. }
    (* the out word n: the first 8 of the 56 local bytes at SPF + 1152 *)
    pose proof K1 as ((LBL1 & errv1 & V1k & REL1 & WF1 & BAND1 & CH1 & SCR1 & HP1 & PA1 & PH1 & PT1 & PB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1
                       & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1k & AUX1) & DI1 & MF1 & _ & _ & _ & _ & _ & _ & _ & BD1 & PRA1).
    destruct BD1 as (_ & _ & _ & _ & _ & (loc1 & BLOC1)).
    pose proof (rw_cells_split_CB psegs m1 (ac_sp F + 1152) [] 56 loc1 [] [8; 48]%nat BLOC1 ltac:(reflexivity)) as SS. cbn [mk_CB_cells app] in SS.
    lazymatch type of SS with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (lc0 := a) in SS; set (lc1 := b) in SS end.
    pose proof (rw_cells_cb_words m1 (ac_sp F + 1152) [] 1 lc0 [CB 48 lc1] SS) as SS1. cbn [zcells zjunks app map firstn skipn] in SS1. clear SS.
    pose proof (proj1 (rw_cells_app psegs m1 (ac_sp F + 1152) [_] [CB 48 lc1]) SS1) as [LC0 LC1].
    cbn [cells_size csize Nat.add] in LC1. change (Z.of_nat 8) with 8 in LC1. clear SS1.
    (* ==== us11: the flag's branch ==== *)
    eapply (us11 _ (ac_sp F) (flag_val cC P) _ m1 FR fc); [lia| lia| lia| exact MI1| exact LC0| |].
    - (* ===== no extra: the name stage at once ===== *)
      intros FZ. rewrite FZ in FV. revert FV. destruct (fst (PA_model.flagD dC)); intros FV; [cbn in FV; lia|].
      apply evt_done. cbv beta iota.
      eapply (implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (NAME F d dF m m1 st c1 LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR
        | reflexivity | intros X; exfalso; apply X; reflexivity | exact FRM ].
    - (* ===== an extra: n := 0 ; dsl_take(V, 256, &n) ===== *)
      intros m1s FNZ C0 MU1s WM1s MI1s.
      assert (FT : fst (PA_model.flagD dC) = true) by (revert FV; destruct (fst (PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      rewrite FT. cbv beta iota.
      (* a8K across the zero store (the locals band re-formed) *)
      assert (LC1s : rw_cells psegs m1s (ac_sp F + 1152 + 8) [CB 48 lc1]).
      { eapply rw_cells_transport; [exact LC1| exact MU1s| exact WM1s|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
      assert (LOC1s : exists loc, rw_cells psegs m1s (ac_sp F + 1152) [CB 56 loc]).
      { eapply rw_bandO; [eapply rw_catO; [exact C0| exact LC1s| cbn [cells_size csize Nat.add]; lia]| reflexivity]. }
      assert (V1s : VAT psegs m1s (ac_sp F + P_V_OFF) c1).
      { unfold VAT in *. eapply rw_cells_transport; [exact V1k| exact MU1s| exact WM1s|].
        rewrite VmCells.vcells_size. unfold VSIZE, P_V_OFF. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (ST1s : stk psegs m1s (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST1k| exact MU1s| exact WM1s| cbn; split; [lia| exact I]]. }
      assert (CWL1 : a8_callWL F [(ac_sp F + 1152, ac_sp F + 1160)]).
      { unfold a8_callWL, P_V_OFF, P_LOCALS_OFF. constructor; [right; cbn; lia| constructor]. }
      assert (PCF1 : d_pc dF <= d_fe dF) by (pose proof (vw_cur _ WF1) as X; lia).
      assert (K1s : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1s c1).
      { eapply (a8K_callL F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dF st m1 m1s c1 c1 _ AOK K1 MU1s WM1s CWL1 MI1s ST1s V1s REL1 WF1);
          first [ reflexivity | exact DI1 | exact (ArmKitP.mf_refl 0 dF ltac:(lia) PCF1) | exact LOC1s ]. }
      pose proof K1s as ((LBLs & errvs & Vs & RELs & WFs & BANDs & CHs & SCRs & HPs & PAs & PHs & PTs & PBs & LRs & AEFs & SOs & PAYs & CFGs
                          & IB1s & IB2s & IB3s & ERRs & UPs & URs & MEMIs & STs & AUXs) & DIs & MFs & _ & _ & _ & _ & _ & _ & _ & _ & _).
      pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F dF st m1s c1 (pre ++ LA0) LBLs AOK Vs RELs WFs CHs HPs IB1s IB2s IB3s) as (WFC1 & PRE1 & PPOS1 & PTOP1).
      pose proof RELs as (E1s & _).
      pose proof PRE1 as (_ & _ & _ & _ & PL1 & PCFEc1 & FEPL1 & _ & _).
      pose proof (wf_pc c1 WFC1) as Rpc. unfold zu64 in Rpc.
      assert (ZPL1 : zlength (d_prog dF) = mv_prog_len c1) by (rewrite <- PL1, to_bytes_length; reflexivity).
      assert (PLEN1 : mv_prog c1 + mv_prog_len c1 <= ATOP) by (rewrite E1s, <- ZPL1; exact PTOP1).
      set (P1 := to_bytes (d_prog dF)) in *.
      set (capz := Z.of_N 256%N) in *.
      assert (CAP0 : 0 <= capz) by (unfold capz; lia).
      assert (CAPV : capz = 256) by reflexivity.
      assert (CAPR : Z.of_N 256%N <= 65535) by (cbn; lia).
      (* ---- the model: the take as one state function, then dsl_dup ---- *)
      apply evt_done.
      apply implMD_bind_cps.
      eapply (implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz 256%N) (takeD 256%N)); [intros st0; apply dsl_take_run|].
      pose proof (take_sim hp (ac_pay F) (ac_cfg F) 256%N dF c1 RELs WFs CAPR) as (SB & SR & SW & SK).
      fold capz in SB, SR. fold P1 in SB, SR. unfold take_src in SB, SR. cbn [fst snd] in SB, SR.
      change (H_take.take_vmc c1 P1 capz) with (take_vmc c1 P1 capz) in SR.
      change (H_take.take_w c1 P1 capz) with (take_w c1 P1 capz) in SB.
      pose proof (PA_a26.takeD_prstep 256%N dF) as PS.
      pose proof (PA_a26.takeD_bytes 256%N dF (vw_prog _ WFs)) as FBI.
      set (lt := fst (takeD 256%N dF)) in *. set (dT := snd (takeD 256%N dF)) in *.
      assert (MFT : ArmKitP.mf 0 dF dT) by (apply PA_model.prstep_mf; [exact PS| exact PCF1]).
      assert (DIT : dinv dT) by (eapply PA_model.prstep_dinv; [exact PS| exact PCF1| exact DIs]).
      pose proof (dsl_take_spec_r2_proof.take_w_range c1 P1 capz CAP0 PCFEc1) as (TW0 & TW1 & TW2).
      pose proof (u16_bounds (mv_frame_end c1) P1 (mv_pc c1) PCFEc1) as [U16R PC1R].
      change (snd (u16_fun (mv_frame_end c1) P1 (mv_pc c1))) with (u16_pc c1 P1) in PC1R.
      assert (LENn : zlength lt = take_w c1 P1 capz).
      { pose proof (f_equal (@length _) SB) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
        unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL1 PL1 PC1R Rpc. lia. }
      pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & _).
      cbv beta.
      (* ---- the machine: dsl_take(V, 256, SPF + 1152), the proved DU site ---- *)
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (dsl_take_spec_r2_proof.dsl_take_spec_r2 (ac_sp F) (ac_sp F + 504) (ac_sp F + 1152) c1 P1 capz (ac_lo F) (Z_to_bv 64 0) m1s FR fc);
          [ exact Vs | unfold u8ro; rewrite E1s; exact PAYs | exact MEMIs | exact PRE1 | clear - CAPV; lia
          | exact C0 | clear - A16; Z.div_mod_to_equations; lia | right; unfold VSIZE; lia | right; lia
          | right; clear - PLEN1 CE ALO; lia
          | exact STs | lia | lia | clear - PLEN1 CE ALO; lia ]. }
      cbv beta. intros ms' PO. unfold dsl_take_post in PO.
      destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PBt & ST2 & OC2).
      rewrite (ret_pc_even U8_RET_TK) by (unfold U8_RET_TK; cbn; lia).
      (* a non-empty slice: inside the payload, the model's bytes *)
      assert (SLICE2 : 0 < take_w c1 P1 capz ->
                ac_pay F <= take_ptr c1 P1 /\ take_ptr c1 P1 + take_w c1 P1 capz <= ac_pay F + zlength (d_prog dF)
                /\ bytes_at psegs m2 (take_ptr c1 P1) (to_bytes lt)).
      { intros POS.
        assert (TWE0 : mv_frame_end c1 <= u16_pc c1 P1 -> take_w c1 P1 capz = 0)
          by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
        destruct (Z_lt_ge_dec (u16_pc c1 P1) (mv_frame_end c1)) as [LT|GE];
          [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
        assert (TPE : take_ptr c1 P1 = mv_prog c1 + u16_pc c1 P1)
          by (unfold take_ptr; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
        rewrite TPE, E1s.
        split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL1; clear - TW1 FEPL1; lia|].
        rewrite SB.
        unfold u8ro in PBt.
        pose proof (bytes_at_skipn m2 (mv_prog c1) P1 (Z.to_nat (u16_pc c1 P1)) PBt) as SK1.
        replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c1 P1)) (length P1))) with (u16_pc c1 P1) in SK1
          by (clear - PC1R Rpc FEPL1 PL1; lia).
        rewrite E1s in SK1. apply bytes_at_firstn. exact SK1. }
      set (n := take_w c1 P1 capz) in *.
      set (cT := take_vmc c1 P1 capz) in *.
      (* a8K across the take (the out word holds n; the locals band re-formed) *)
      assert (LC12 : rw_cells psegs m2 (ac_sp F + 1152 + 8) [CB 48 lc1]).
      { eapply rw_cells_transport; [exact LC1s| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
        split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      assert (LOC2 : exists loc, rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]).
      { eapply rw_bandO; [eapply rw_catO; [exact OC2| exact LC12| cbn [cells_size csize Nat.add]; lia]| reflexivity]. }
      assert (CWL2 : a8_callWL F [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 1152, ac_sp F + 1152 + 8); (ac_sp F - 48, ac_sp F)]).
      { unfold a8_callWL, P_V_OFF, P_LOCALS_OFF. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
      assert (K2 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st m2 cT).
      { eapply (a8K_callL F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dT st m1s m2 c1 cT _ AOK K1s MU2 WM2 CWL2 MI2 ST2 V2 SR SW);
          first [ exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS | exact KN | exact DIT | exact MFT | exact LOC2 | reflexivity ]. }
      pose proof K2 as ((LBL2 & errv2 & V2k & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & PA2 & PH2 & PT2 & PB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2
                         & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2k & AUX2) & DI2 & MF2 & SLT2 & NTH2 & PWSL2 & USED2 & RWR2 & _ & _ & BD2 & PRA2).
      assert (STR2 : a8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply a8_struct_keepO; [exact HBS| exact STR1|]. intros A0 cs RC H1 H2.
        assert (RC1 : rw_cells psegs m1s A0 cs).
        { eapply rw_cells_transport; [exact RC| exact MU1s| exact WM1s|]. cbn [disjoint_from]. split; [clear - H2 RH4 CE ALO; lia| exact I]. }
        eapply rw_cells_transport; [exact RC1| exact MU2| exact WM2|]. cbn [disjoint_from].
        split; [clear - H2 RH4 CE ALO; lia|]. split; [clear - H2 RH4 CE ALO; lia|]. split; [clear - H2 RH4 CE ALO; lia| exact I]. }
      (* ---- us12: n <= 65536 (n <= 256) ; dsl_zalloc(V, n) ---- *)
      eapply (us12 _ (ac_sp F) n _ m2 FR fc); [clear - AL CE ALO; lia| clear - AAB AB47; lia| clear - TW0 TW2 CAPV; lia| exact MI2| exact OC2| |].
      { intros z11 BIG. exfalso. clear - BIG TW2 CAPV. lia. }
      intros SM. apply evt_done.
      (* the model: dsl_dup's guards are false (n <= 256), then dsl_zalloc n *)
      assert (LR0 : 0 <= Z.of_nat (length lt) <= 256) by (zl8h LENn; clear - LENn TW0 TW2 CAPV; lia).
      unfold DslPrimD.dsl_dup. cbv beta zeta.
      lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
      2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
          apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LR0; lia. }
      cbv iota.
      replace (lengthN lt + 0)%N with (Z.to_N n).
      2:{ rewrite lengthN_length. zl8h LENn. clear - LENn TW0. lia. }
      assert (EL : map byte_of lt ++ repeatN 0 0 = lt) by (rewrite (DslPrimD.map_byte_of_id lt FBI); apply app_nil_r).
      rewrite EL.
      assert (LRP2 : librepPin librep LA0 b m2 dT (pws cT) (pre ++ LA0) LBL2).
      { exists pre. split; [reflexivity|]. split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PB2| exact LR2]. }
      eapply implMD_bind.
      { pose proof (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof (librepPin librep LA0 b) hp (pin_frame librep LA0 b LR_FRAME)
                      (pin_vm librep LA0 b) (pin_arena librep LA0 b) MALLOC TW) as ZS.
        unfold zalloc_siteA_r2_body in ZS.
        eapply (ZS F dT st m2 cT (pre ++ LA0) LBL2 errv2 (ac_sp F) n FR fc);
          [ exact AOK | exact V2k | exact REL2 | exact WF2 | exact CH2 | exact SCR2 | exact HP2 | exact LRP2 | exact AEF2 | exact SO2
          | exact PAY2 | exact CFG2 | exact IB12 | exact IB22 | exact IB32 | exact ERR2 | exact UP2 | exact UR2 | exact MEMI2 | exact AUX2
          | exact ST2k | unfold ZALLOC_STACK, RMALLOC_STACK; lia | lia | exact A16 | clear - TW0 TW2 CAPV; lia | exact FRM ]. }
      intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret. cbv beta. cbn [fst snd].
      unfold zallocA_post in PO.
      destruct PO as (u0 & u1 & u2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & m3 & errv3 & -> & ZC & CASE).
      unfold wz in *.
      rewrite (ret_pc_even U8_RET_Z2) by (unfold U8_RET_Z2; cbn; lia).
      pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & TRC & PR3 & RP3).
      (* what the grant keeps: the out word (above V, a client cell), the cells of the blocks of [pre] *)
      assert (OC3 : rw_cells psegs m3 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
      { eapply rw_cells_presP_keepO; [exact OC2| exact PR3| clear; lia| clear - AAB AB47; cbn [cells_size csize Nat.add]; lia|].
        intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn [cells_size csize Nat.add] in Ha. clear - Ha Y. lia. }
      assert (KEEPB3 : forall b0 A0 cs, In b0 pre -> rw_cells psegs m2 A0 cs -> blk_addr b0 <= A0 ->
                         A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegs m3 A0 cs).
      { intros b0 A0 cs Hb RC H1 H2.
        pose proof (pre_rangeO st (ac_lb F) pre LA0 LBL2 m2 b0 HP2 Hb) as (Q1 & Q3 & Q4 & Q5).
        eapply rpres_rw_cells; [exact RP3| exact RC| |].
        - right. right. exists b0. split; [apply in_pre_heapO; exact Hb| split; [exact H1| exact H2]].
        - intros a Ha Xa. unfold vwin_al, P_V_OFF in Xa. clear - Ha Xa H1 H2 Q4 CE ALO. lia. }
      assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply a8_struct_keepO; [exact HBS| exact STR2|]. intros A0 cs RC H1 H2. exact (KEEPB3 hb A0 cs INhb RC H1 H2). }
      assert (BAND3 : PCONSTS_any F m3).
      { destruct BAND2 as (af & rp & B1 & B2 & B3). exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF in *.
        split; [apply (TRC _ _ B1); [lia| unfold const_cellsC; cbn [cells_size csize Nat.add]; lia]|].
        split; [apply (TRC _ _ B2); [lia| unfold const_cells; cbn [cells_size csize Nat.add]; lia]|].
        apply (TRC _ _ B3); [lia| rewrite const_cellsB_size; lia]. }
      assert (BD3 : a8_bands F m3 hnv) by exact (a8_bands_siteO F m2 m3 hnv AOK BD2 TRC PR3).
      assert (PRA3 : presP F (winArmP F) m m3).
      { eapply presP_trans; [exact PRA2| eapply presP_weakenO; [| exact PR3]]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      destruct ok; cbv iota.
      + (* ======== granted: the extra's block in front of [pre] ======== *)
        destruct CASE as (p & A & Ed9 & Ea0 & RBR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 w0.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (zalloc_siteA_r2_proof.zgrant_fields dT p (16 + n)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & _).
        destruct LR3 as (pre3 & _ & _ & _ & _ & _ & LRb3).
        assert (PCT : d_pc dT <= d_fe dT) by (pose proof (vw_cur _ SW) as X; lia).
        assert (NIN : ~ In (p, A, 16 + n) pre).
        { intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : (p, A, 16 + n) <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (BS : blk_size (p, A, 16 + n) = 16 + n) by reflexivity.
        assert (BA : blk_addr (p, A, 16 + n) = A) by reflexivity.
        (* every block of the entry lists lies apart from the fresh block *)
        assert (APB : forall b0, In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL2) -> blk_addr b0 + blk_size b0 <= A \/ A + (16 + n) <= blk_addr b0).
        { intros b0 Hb.
          assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: pre ++ LA0) ++ LBL2)).
          { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
            apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
          assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
          { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. intros E.
            apply in_app_or in Hb. destruct Hb as [Hb|Hb].
            - symmetry in E.
              exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: pre ++ LA0) ++ LBL2) b0 (p, A, 16 + n) ND Hb
                       ltac:(apply in_or_app; left; left; reflexivity) E).
            - rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
              apply NoDup_cons_iff in ND. destruct ND as [NI _].
              apply NI. rewrite E. apply in_map. exact Hb. }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
          cbn in DJ. clear - DJ. lia. }
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m3
                       (zgrow_c cT A (16 + n))).
        { split.
          { exists LBL2, errv3.
            split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact BAND3|].
            split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3|].
            split; [rewrite G_ar, PA2; reflexivity|].
            split; [rewrite G_h; exact PH2|]. split; [rewrite G_t; exact PT2|]. split; [rewrite G_bl; exact PB2|].
            split; [exact LRb3|].
            split; [unfold allocinj_cells in AEF3 |- *; rewrite ?G_cf, ?G_sc, ?G_an; exact AEF3|].
            split; [exact SO3|].
            split; [rewrite G_pg; exact PAY3|]. split; [rewrite G_cf; exact CFG3|].
            split; [exact IB12|]. split; [rewrite G_cf; exact IB22|]. split; [rewrite G_pg; exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact MI3|]. split; [exact ST3| exact AUX3]. }
          split; [apply zgrant_dinvO; [exact DI2| lia| exact WF3]|].
          split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF2| exact (zgrant_mfO dT p _ PCT)| lia| lia]| lia]|].
          split; [exact SLT2|]. split; [rewrite G_h; exact NTH2|]. split; [exact PWSL2|].
          split; [exact USED2|]. split; [exact RWR2|]. split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        (* the common end: the two stores (us14) and the name stage *)
        assert (CONT : forall (m4 : mem) (v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v28 v29 v30 v31 : word),
                  a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m4 (zgrow_c cT A (16 + n)) ->
                  a8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
                  rw_cells psegs m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)] ->
                  rw_cells psegs m4 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)] -> mem_inv psegs m4 ->
                  evt psegs (fun ms' => implM psegs (a8_nMO slot hnv ds1 z1 hn1 rw text time os xf hcrc (Some lt) (zgrant dT p (16 + n))) st9
                                          (a8_qacc librep hp F d m) ms')
                    (MS (mkR v1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) v5 v6 v7 (Z_to_bv 64 (blk_addr hb + 16)) v9
                             v10 v11 v12 v13 v14 v15 v16 v17 v18 (Z_to_bv 64 (A + 16))
                             (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
                             (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) v28 v29 v30 v31)
                         FR (Z_to_bv 64 U8_RET_MC) fc None m4 (seg_rom psegs))).
        { intros m4 v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v28 v29 v30 v31 K4 STR4 BUF4 OC4 MI4.
          pose proof K4 as ((LBL4 & _ & _ & _ & _ & _ & _ & _ & HP4 & _) & _).
          eapply (us14 _ (ac_sp F) (blk_addr hb + 16) n (Z_to_bv 64 (A + 16)) (Z_to_bv 64 0) (Z_to_bv 64 0) m4 FR fc);
            [ clear - AL CE ALO; lia | clear - AAB AB47; lia | clear - RH1; lia | clear - RH4 HBS CE ALO AAB AB47; lia
            | clear - TW0 TW2 CAPV; lia | exact MI4 | exact OC4 | | ].
          { pose proof (midT_ext_cells _ _ _ _ _ _ (proj1 (proj2 STR4))) as X.
            replace (blk_addr hb + 16 + 24) with (blk_addr hb + 40) by (clear; lia). exact X. }
          intros m5 C5 MU5 WM5 MI5. apply evt_done.
          assert (K5 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m5 (zgrow_c cT A (16 + n))).
          { eapply (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) _ st9 m4 m5 _
                      (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
              [exact AOK| exact K4| exact MU5| exact WM5| exact MI5| clear; lia| clear; lia| clear - HBS; lia]. }
          assert (STR5 : a8_struct m5 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO (Some lt)) (if hcrc then 1 else 0)
                           (A + 16) 0 0).
          { destruct STR4 as (S1 & S2 & S3 & S4).
            replace (xlenO (Some lt)) with n by (cbn [xlenO]; rewrite LENn; reflexivity).
            split; [eapply rw_cells_transport; [exact S1| exact MU5| exact WM5| cbn; lia]|].
            split.
            { eapply midT_set_ext; [exact S2| | exact WM5|].
              - replace (blk_addr hb + 40 + 12) with (blk_addr hb + 16 + 36) by (clear; lia).
                replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by (clear; lia). exact MU5.
              - replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by (clear; lia). exact C5. }
            split; [eapply rw_cells_transport; [exact S3| exact MU5| exact WM5| cbn; lia]|].
            eapply rw_cells_transport; [exact S4| exact MU5| exact WM5| cbn; lia]. }
          assert (HBN5 : hbufO m5 ((p, A, 16 + n) :: pre) (Some lt) (p, A, 16 + n) (A + 16)).
          { eapply (hbufO_storeO st9 (ac_lb F) ((p, A, 16 + n) :: pre) LA0 LBL4 m4 m5 (Some lt) (p, A, 16 + n) (A + 16) hb
                      (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
              [exact HP4| right; exact INhb| intros _; exact NHB| clear; lia| clear - HBS; lia| exact MU5| exact WM5|].
            unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
            split; [rewrite BS; zl8h LENn; clear - LENn; lia|]. split; [exact BUF4|].
            split; [exact FBI| zl8h LENn; clear - LENn TW2 CAPV; lia]. }
          eapply (NAME F d (zgrant dT p (16 + n)) m m5 st9 (zgrow_c cT A (16 + n)) LA0 ((p, A, 16 + n) :: pre) b slot hnv ds1 z1 hn1 rw pv
                    text time os xf hcrc (Some lt) hb (p, A, 16 + n) (A + 16) FR fc);
            [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K5 | exact STR5 | exact TR | exact OSR | exact XFR
            | exact HBN5 | intros _; exact NHB | exact FRM ]. }
        (* ---- us13: q <> 0 ; n = 0 -> the stores at once ; else memcpy(q, lit, n) ---- *)
        assert (QR : 0 <= A + 16 < 2^64) by (clear - RA1 RA3 RA4 TW0 CE ALO AAB AB47; lia).
        assert (NR : 0 <= n < 2^64) by (clear - TW0 TW2 CAPV; lia).
        eapply (us13 _ (ac_sp F) (A + 16) n _ m3 FR fc); [exact QR| exact NR| | |].
        * intros Q0. exfalso. clear - Q0 RA1. lia.
        * intros _ N0.
          apply CONT; [exact K3| exact STR3| | exact OC3| exact MI3].
          assert (LT0 : length lt = 0%nat) by (zl8h LENn; clear - LENn N0; lia).
          apply length_zero_iff_nil in LT0. rewrite LT0. cbn [length map].
          replace (Z.to_nat n) with 0%nat in BP3 by (clear - N0; lia). cbn [repeat] in BP3. exact BP3.
        * intros _ NN0.
          assert (NPOS : 0 < n) by (clear - NN0 TW0; lia).
          destruct (SLICE2 NPOS) as (SP1 & SP2 & SP3).
          (* the source at m3: the take's bytes inside the payload, kept by the grant *)
          zl8h IB2s.
          assert (SRC3 : bytes_at psegs m3 (take_ptr c1 P1) (to_bytes lt)).
          { eapply rpres_bytes_at; [exact RP3| exact SP3| |].
            - right; right. exists (ac_buf F). split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length.
              zl8h LENn. clear - SP1 SP2 IB1s IB2s IB3s LENn. lia.
            - intros a Ha. unfold vwin_al, P_V_OFF. rewrite to_bytes_length in Ha. zl8h LENn. clear - Ha SP2 PTOP1 CE ALO LENn. lia. }
          pose proof (APB (ac_buf F) ltac:(apply in_or_app; left; exact INB)) as DJB.
          assert (TPR : 0 <= take_ptr c1 P1 < 2^64) by (clear - SP1 SP2 PTOP1 PPOS1 CE ALO AAB AB47 TW0; lia).
          eapply evt_cut.
          { eapply memcpy_spec with (src := to_bytes lt) (junk := repeat (Z_to_bv 8 0) (Z.to_nat n));
              rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR), ?(unsigned_lit _ TPR);
              [ exact SRC3 | rewrite to_bytes_length; zl8h LENn; clear - LENn TW0; lia | exact BP3 | | exact MI3 ].
            zl8h LENn. clear - DJB SP1 SP2 IB1s IB2s IB3s LENn. lia. }
          cbv beta. intros ms' PO. unfold memcpy_post in PO.
          destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m4 & -> & MU4 & WM4 & MI4 & DST4 & SRC4).
          rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR) in MU4. rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR) in DST4.
          rewrite (ret_pc_even U8_RET_MC) by (unfold U8_RET_MC; cbn; lia).
          assert (K4 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m4 (zgrow_c cT A (16 + n))).
          { eapply (a8K_storeB F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) _ st9 m3 m4 _ (p, A, 16 + n) (A + 16) (A + 16 + n));
              [exact AOK| exact K3| exact MU4| exact WM4| exact MI4| left; reflexivity| rewrite BS; clear - TW2 CAPV; lia
              | rewrite BA; clear; lia| clear - TW0; lia| rewrite BA, BS; clear; lia]. }
          assert (APhb : blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb) by (apply APB; apply in_pre_heapO; exact INhb).
          assert (STR4 : a8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
          { eapply a8_struct_keepO; [exact HBS| exact STR3|]. intros A0 cs RC H1 H2.
            eapply rw_cells_transport; [exact RC| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [clear - APhb H1 H2; lia| exact I]. }
          assert (OC4 : rw_cells psegs m4 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
          { eapply rw_cells_transport; [exact OC3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize]. split; [clear - RA4 CE ALO; lia| exact I]. }
          assert (BUF4 : rw_cells psegs m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)]).
          { replace (length lt) with (Z.to_nat n) by (zl8h LENn; clear - LENn TW0; lia). exact DST4. }
          eapply CONT; [exact K4| exact STR4| exact BUF4| exact OC4| exact MI4].
      + (* ======== refused: no extra ======== *)
        destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 w0.
        destruct LR3 as (pre3 & _ & _ & _ & _ & _ & LRb3).
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st9 m3 cT).
        { split.
          { exists LBL2, errv3.
            split; [exact V3|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND3|]. split; [exact CH3|]. split; [exact SCR3|].
            split; [exact HP3|]. split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PB2|].
            split; [exact LRb3|]. split; [exact AEF3|]. split; [exact SO3|]. split; [exact PAY3|]. split; [exact CFG3|].
            split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact MI3|]. split; [exact ST3| exact AUX3]. }
          split; [exact DI2|]. split; [exact MF2|].
          split; [exact SLT2|]. split; [exact NTH2|]. split; [exact PWSL2|].
          split; [exact USED2|]. split; [exact RWR2|]. split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        eapply (us13 _ (ac_sp F) 0 n _ m3 FR fc);
          [lia| clear - TW0 TW2 CAPV; lia| | intros X; exfalso; apply X; reflexivity| intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        eapply (NAME F d dT m m3 st9 cT LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR
          | reflexivity | intros X; exfalso; apply X; reflexivity | exact FRM ].
  Qed.
End U8E.
