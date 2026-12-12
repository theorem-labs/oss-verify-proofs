(*           (               ),            (             ,     ): the r2 proof of ARM 24 (OP_INF_BACK) of target_run on
   the r2 ASAN+UBSAN pin (api r2         , lps         ), over the AU vocabulary.                 11-15 Both
   D17b/Both/DUA/Sp/A24A.v (inf_back_A, Section Arm24A;                      , read through a replay filter) by symbol plus
   offset, the machine side by my walk D17b/DUAU/Tr2/Pf/AU_A24_walk.v.
   - Section ArmAU24: Theorem inf_back_AU : arm_stmtA .. LIB hp AI glob_shzA 24 at the free srep / trep / hp (Section
     Variables), every callee a site or law hypothesis (           's shape        /       ,                  ). The two
     branches of inflateBackInit_'s rc: init failed (note, DSL_LIBERR); init OK (memset of c + 8, the ctx, inflateBack and
     inflateBackEnd through zib_libA_r2, ONE invariant close m6 -> m9 at the zput window (close_callA24w over LIBWA, fpk,
     minvo_setwinA), the two notes, ret (rc = Z_STREAM_END ? DSL_OK : DSL_LIBERR)); both exits through exitA24 (au24_x, the
     accounting tail at its rc clamp, acct_post_clamp_r2A).
   -     (Qed 6.66 s): the theorem's proof is cut into the Section lemmas inf_back_AU_c01 .. c10, each statement the proof
     state at its cut (printed by a       build; pruned to the names its tactics read, arithmetic facts, wmono facts), each
     proof the original tactics.
   - Section ArmAU24I: Theorem AU_A24_proof : Seg.AU_A24.AU_A24_stmt (                 ed.2) at the AU instance, through
     ArmBudA.arm_stmtAxB_of0 (BK24 / BKK24), as AU_A21_proof.
   Symbol plus offset only. Every proof ends in Qed; nothing is assumed beyond the Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA ZArmsGen BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS AFpZoneA ShadowKitA A_hclearA RelroLawsA A_hsiteA ArmKit25A
  ArmReadA ASpKitR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_i2wStmt ZiBackStmtA A_ibiwStmt A_ibewStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 note_siteA_r2 stage_siteAo_r2 dsl_u8_specA_r2
  dsl_flag_specA_r2 memsetA_spec_r2 acct_post_r2 zib_libA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA ZtWinA ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A24_lib AU_A21_libF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf Require U_A24_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines_IB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_zfmts Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA AKitDefs ArmBandA NoteKitA A_ksiteA A_sitesA
  A_pendGLA A_pendCloseA A_hputLS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A24.   (* the row statement, ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A24_walk.   (* the machine walk (mine, published with this text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AU_A24_proof () := KReplay.lz_vm "#$Z]I;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr28ArmStmtA5actxA00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C!vCr8actx_okA!tG25Logic2eq!ta/!v;4Z!t_u5ac_s1!s|xp!s|s6presFAC=!s}h2Pf<AU_A24_proof7ArmAU246winA24!u3s9pscratchAC9!t$Z3Lib4Step8rw_cellsC:!tsd6DAUImg5psegsC56Stdlib6ZArith6BinInt1Z3add!y;wfr!~j>Z!~E/!}V82I!vj_5Cells4cell00K!spk5!u&<3nat!uI>!sE$1!uhB1!#5OF!~-k7ShadowA9s!s-$_of!}2z3W248ib!{;&!t2}<ib_sh_closed!#7%73and!#8e3!#7D&x!#6~mSpFrame6A_SCR1!s}y2!s}y3!s}y4!s}s;A_TR_LOCALS!t&s<fkband!zp&!|}q4shz!z#k9!sz%WrA3shw!#7ir=!#@]&_site!t+s:!t+$siteA!#:7;6modulo!#9<?1!sd<2le!#<|_8RunConst4ATOP!#;gvlo!s|s;ARM_STACK_A!u$wab!#?+<powC4!sC&5Lists4List2In!#HW<prod00!wm\4Spec8AsanCtrl4aptr!uls6ac_buf!xmxbC<!s|h5AsanW5ABase6al_to!#Hms4ac_L!t}v4ablk!s~v7al_fake!t%p;AFake_iface6FAKESZI!x0wblock!#Ouxf!w3yb_addr!t%zsizeK!w-}1!t&ykind02!z>|8fk_fsiz!#=/s7A_V_OFF!s~s8A_V_SIZE!y<v:AMALLOC_PC!#4Rwl_U!#D5jLayoutA8amem_rng!w,s3V!#>8t;atraces_ok!#Z?z2BA;shbA_bound!#WR<2ltC>!tP{2AB3K!#Jmk!xY':HIGHMEM_LO!#Efh7ATOP_lo!st\6Common7RunDraw:atop_range!w><>pow_pos_nonneg!#SJ74True00!sj<:pow!sf&!#DW'9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_modC!#UG7not!#F/<mul!sC=div!sC<=mod!v'$!zk$!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!wE=1!yz`9LiaTuning9zify_doneK!#iD:1!#IN;:comparison!x~>7!sL%eI!x{5:ZM!s1';!s\%!u@$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Lc<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE1!t?D3Op2!spG!#f{=!v=$!#dY<!#r=&2!wF<8B!ul&C!yo@CZ!sT$Checker_sou!w{?bool!#u3-!sF81!t@A=!t@0C!zk<4find!#<WzAF!#Di'K!t|@!}/03!xhD5Psatz06!sOK4!y;>3Pol!#j+>1Z!t_M2!u\N!sRO1!#49?3!sD@!~;G7!|zI!~7F5!t<F5!t<I5!#>775False!#6_G3!sJF6!#kh8or00!#=|78eq_ind_!#[Bj!#f%&3SHB!y|K5!sOK7!~6|M=!#r$'_div!#=M73a!#9Q$!#=h7x01!#MTi2Pf;!tk$1_libF?!#zq&_!#}{%!#fo;of_natC!#wUd:!t>%size!uJy;aclient_stk!#7p5;ZifyClasses7rew_iff!sMB9and_morph!{L9iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#<I;3na!#AE8!#4u17!y,`3TacA!zF+split_CB!syd7sum!zq$!uT<app!t4d;mk_CB!#t>%!t8+!#k'$7ListDef6firstn!sE;5skipn!yp85proj1!#P\b;Startup_kit<!w/+app!tB=2K!#87:2!#\lsab3!#c&$!t#w!#3mm!#\g-9in!#TE$s!t'p=AMalloc!#b#$3aci!#pCtlib_w!xM<1!y&86!#=^$!#8Le8!z;&!#9@`3Mem5wr_!#:/g!ta&wf!tad8bytes!tdi;!td%!sx$!~_c:Stdio_pure!#>/+recas!#5t23Nat3add!#63;6length!#9NA;!#<F%_rev!yg87iff_sym!#?V24Znat5Nat2Z7inj_iff!#Yn+!sH$8PeanoNa!ty,!siB!sIA9is!#^72!#{h,:!ud%!#6&$!sE59app_nil!#F^k!$-f'9!$-f%sh!xjn!#8J0!#BZwA!#BZ'!#Fo$fk!#`V<sub!#J5q4nshz!#<t;repeatC!$LV?7Z_to_bv!v<kZi;ZiBack!#kt$IB_LENFIX_A!#3sc7mem_in!tyz<IB_DIST!tz%!#N|qshz!u+y:IB_ORDER_A!t/m9A_i2wStmt@A_ZLIB_VERSION!v7t7addr_ok!#H@D4!#Qb|8nshz_val!#Q$y!#;j&!#Q$&!#6V5=!}a%_!#9b%!tVxB!#4X1stk!t7y<wr!ud,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation MDA B := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B).
Local Notation wz z := (Z_to_bv 64 z).
Module W24 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_walk.
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module AH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module BA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmBandA.

(** the k-th word of a run of slot words *)
Lemma wcells_nthA : forall m A zs k,
  rw_cells psegs m A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells zs) -> (k < length zs)%nat ->
  rw_cells psegs m (A + 8 * Z.of_nat k) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (nth k zs 0))].
Proof.
  intros m A zs. revert A. induction zs as [|z zs IH]; intros A k H K; [cbn in K; lia|].
  assert (E : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (z :: zs)
              = [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz z)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells zs)
    by reflexivity.
  rewrite E in H. apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m _ _ _)) in H.
  destruct H as [H0 H1]. destruct k as [|k].
  - cbn [nth]. replace (A + 8 * Z.of_nat 0) with A by lia. exact H0.
  - cbn [nth]. cbn [length] in K.
    change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz z)])) with 8 in H1.
    pose proof (IH (A + 8) k H1 ltac:(lia)) as X.
    replace (A + 8 * Z.of_nat (S k)) with (A + 8 + 8 * Z.of_nat k) by lia. exact X.
Qed.

(** the slot words arm 24 loads (target_run+0x1074 .. +0x357c): s1 + 16, 24, 64, 72, 368, 408, 440, 472 *)
Lemma au24_slotsA : forall F m, pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 408))]
  /\ rw_cells psegs m (ac_s1 F + 24) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 400))]
  /\ rw_cells psegs m (ac_s1 F + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FAR_BASE)]
  /\ rw_cells psegs m (ac_s1 F + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 256))]
  /\ rw_cells psegs m (ac_s1 F + 368) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ac_fr F + 160))]
  /\ rw_cells psegs m (ac_s1 F + 408) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE)]
  /\ rw_cells psegs m (ac_s1 F + 440) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)]
  /\ rw_cells psegs m (ac_s1 F + 472) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_BASIS)].
Proof.
  intros F m (s & SC & R1 & R2 & R3 & R4). unfold slots_ctxA in SC. cbv zeta in SC.
  destruct SC as (_ & _ & H16 & H24 & _ & _ & _ & _ & H64 & H72 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & H368 & _ & _ & _ & _ & H408 & _ & _ & H440 & _ & _ & _ & H472).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in R1, R4.
  pose proof (wcells_nthA m _ _ 2 R1 ltac:(cbn; lia)) as S16.
  pose proof (wcells_nthA m _ _ 3 R1 ltac:(cbn; lia)) as S24.
  pose proof (wcells_nthA m _ _ 8 R1 ltac:(cbn; lia)) as S64.
  pose proof (wcells_nthA m _ _ 9 R1 ltac:(cbn; lia)) as S72.
  pose proof (wcells_nthA m _ _ 0 R4 ltac:(cbn; lia)) as S368.
  pose proof (wcells_nthA m _ _ 5 R4 ltac:(cbn; lia)) as S408.
  pose proof (wcells_nthA m _ _ 9 R4 ltac:(cbn; lia)) as S440.
  pose proof (wcells_nthA m _ _ 13 R4 ltac:(cbn; lia)) as S472.
  cbn [nth OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4]
    in S16, S24, S64, S72, S368, S408, S440, S472.
  rewrite H16 in S16. rewrite H24 in S24. rewrite H64 in S64. rewrite H72 in S72.
  rewrite H368 in S368. rewrite H408 in S408. rewrite H440 in S440. rewrite H472 in S472.
  #[local] Ltac slot_at H k := match type of H with rw_cells _ _ ?A _ => replace A with k in H by (simpl; lia) end.
  slot_at S16 (ac_s1 F + 16). slot_at S24 (ac_s1 F + 24). slot_at S64 (ac_s1 F + 64). slot_at S72 (ac_s1 F + 72).
  slot_at S368 (ac_s1 F + 368). slot_at S408 (ac_s1 F + 408). slot_at S440 (ac_s1 F + 440). slot_at S472 (ac_s1 F + 472).
  repeat (split; [assumption|]). assumption.
Qed.

(** a step whose write set is [(l, h)] plus W, cut in two at an intermediate memory (11-15 A24A.v l.127 hyb24,    ) *)
Lemma hybA : forall (m m' : word -> option byte) (l h : Z) W,
  munch ((l, h) :: W) m m' -> wmono psegs m m' -> (forall x : word, l <= bv_unsigned x < h -> m x <> None) ->
  exists m'' : word -> option byte,
    munch W m m'' /\ wmono psegs m m'' /\ munch [(l, h)] m'' m' /\ wmono psegs m'' m'
    /\ munch [(l, h)] m' m'' /\ wmono psegs m' m'' /\ (forall x, m'' x = m x \/ m'' x = m' x).
Proof.
  intros m m' l h W MU WM MP.
  exists (fun x : word => if ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool then m x else m' x).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros x Hx. cbv beta. destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [reflexivity|].
    apply MU. cbn [outside]. split; [| exact Hx].
    apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E| apply Z.ltb_ge in E]; lia.
  - intros x Hx. unfold wview in Hx |- *. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [exact Hx|].
    pose proof (WM x) as Y. unfold wview in Y. exact (Y Hx).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
  - intros x Hx. unfold wview in Hx |- *. cbv beta in Hx.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| exact Hx].
    pose proof (WM x) as Y. unfold wview in Y. exact (Y Hx).
  - intros x Hx. cbn [outside] in Hx. destruct Hx as [Hx _]. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E; [| reflexivity].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
  - intros x Hx. unfold wview. cbv beta.
    destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool eqn:E.
    + apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
      destruct (m x) eqn:Ex; [discriminate| exfalso; exact (MP x (conj E1 E2) Ex)].
    + exact Hx.
  - intros x. cbv beta. destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool; [left| right]; reflexivity.
Qed.

(** a slice of a byte run (11-15 A_tr_24B.ib_bytes_slice,    ) *)
Lemma ib_bytes_sliceA : forall (m : word -> option byte) a bs off k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m a bs -> (off + k <= length bs)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in H.
  destruct H as [_ H]. rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in H.
  destruct H as [H _]. exact H.
Qed.

(** st's and c's shadow bytes, as the open band pattern has them (fr 8-aligned): zero (11-15 A_tr_24B.ib_shz_open, AU) *)
Lemma ib_shz_openA : forall (m : word -> option byte) B,
  rw_cells psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of B + 32) (W24.ib_cells W24.ib_sh_open) ->
  0 <= B -> B mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (B + 256) 112
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (B + 400) 48.
Proof.
  intros m B H B0 B8. destruct H as [[_ BA] _].
  assert (EL : length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes (W24.ib_cells W24.ib_sh_open)) = 24%nat)
    by reflexivity.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro. split.
  - assert (E1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (B + 256)
                 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of B + 32 + Z.of_nat 0).
    { rewrite !AM.shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (B + 256) 112 = 14%nat).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((B + 256 + 112 - 1) / 8 - (B + 256) / 8 + 1) with 14 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite E1, E2.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_ext;
      [exact (ib_bytes_sliceA m _ _ 0 14 BA ltac:(rewrite EL; lia))| vm_compute; reflexivity].
  - assert (E1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (B + 400)
                 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of B + 32 + Z.of_nat 18).
    { rewrite !AM.shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (B + 400) 48 = 6%nat).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((B + 400 + 48 - 1) / 8 - (B + 400) / 8 + 1) with 6 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite E1, E2.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_ext;
      [exact (ib_bytes_sliceA m _ _ 18 6 BA ltac:(rewrite EL; lia))| vm_compute; reflexivity].
Qed.

(** the band shadow write of au24_s0 / au24_x leaves the 4 redzone bytes between st's and c's shadow as they were (f2 in
    both patterns): its munch window refined to the two runs it changes *)
Lemma gap_keepA : forall (m m1 : word -> option byte) SB c0 c1,
  rw_cells psegs m (SB + 32) (W24.ib_cells c0) -> rw_cells psegs m1 (SB + 32) (W24.ib_cells c1) ->
  (c0 = W24.ib_sh_closed \/ c0 = W24.ib_sh_open) -> (c1 = W24.ib_sh_closed \/ c1 = W24.ib_sh_open) ->
  AddrAU.img_hi <= SB -> SB + 56 <= 2^64 ->
  munch [(SB + 32, SB + 56)] m m1 -> munch [(SB + 32, SB + 46); (SB + 50, SB + 56)] m m1.
Proof.
  intros m m1 SB c0 c1 [[W0 (_ & _ & B0)] _] [[W1 (_ & _ & B1)] _] C0 C1 SBI SBB MU x Hx.
  cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
  pose proof (bv_unsigned_in_range 64 x) as XR.
  destruct (Z_lt_le_dec (bv_unsigned x) (SB + 46)) as [L|L].
  { apply MU. cbn [outside]. split; [lia| exact I]. }
  destruct (Z_lt_le_dec (bv_unsigned x) (SB + 50)) as [L2|L2].
  2: { apply MU. cbn [outside]. split; [lia| exact I]. }
  set (i := Z.to_nat (bv_unsigned x - (SB + 32))).
  assert (Hi : (i < 24)%nat) by (subst i; lia).
  assert (Ex : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SB + 32 + Z.of_nat i) = x).
  { apply bv_eq. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  assert (L0 : length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes (W24.ib_cells c0)) = 24%nat)
    by (destruct C0 as [-> | ->]; reflexivity).
  assert (L1 : length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes (W24.ib_cells c1)) = 24%nat)
    by (destruct C1 as [-> | ->]; reflexivity).
  pose proof (B0 i ltac:(rewrite L0; exact Hi)) as E0. pose proof (B1 i ltac:(rewrite L1; exact Hi)) as E1.
  rewrite Ex in E0, E1. rewrite ref_mrd_overlay in E0, E1 by lia.
  rewrite E0, E1.
  assert (G : (i = 14 \/ i = 15 \/ i = 16 \/ i = 17)%nat) by (subst i; lia).
  destruct C0 as [-> | ->], C1 as [-> | ->]; destruct G as [G|[G|[G|G]]]; rewrite G; reflexivity.
Qed.

(** a sub-range of a writable range (11-15 A24A.v wr_at_sub24,    ) *)
Lemma wr_at_subA : forall (m : word -> option byte) a n a' n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m a n ->
  a <= a' -> a' + n' <= a + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m a' n'.
Proof.
  intros m a n a' n' (Ha & Hn & H) H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia.
Qed.

                                                          
Lemma nodup_app_apart24 : forall {T} (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros T l1. induction l1 as [|h t IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  inversion ND as [|h' t' NI ND']; subst. destruct Hx as [<-|Hx].
  - intros <-. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

(** cells whose every byte a step keeps (its value, its mapping) ride through the step (the shape of
    AU_A21_libF.rw_cells_presFA, over a pointwise keep) *)
Lemma rw_cells_keepA : forall (m m' : word -> option byte) A cs,
  (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
         wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
  rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs K [[Hwf (Ha & Hl & Hb)] (Wa & Wn & Hw)].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as EL.
  split; [split; [exact Hwf|]|].
  - split; [lia|]. split; [lia|]. intros i Hi.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in *.
    destruct (K (A + Z.of_nat i) ltac:(rewrite <- EL; lia)) as [E _]. rewrite E. apply Hb. exact Hi.
  - split; [lia|]. split; [lia|]. intros i Hi.
    destruct (K (A + i) ltac:(lia)) as [_ W1]. apply W1, Hw, Hi.
Qed.

(** the D-state frames of arm 24's steps as ArmKit25A.mf: the stage site's mfA (the same fields), the init call's tick,
    the note's D-state (note_siteA_r2.vnote_dA is ArmKit25A.vnote_d word for word) *)
Lemma mf_of_mfA : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' H. destruct H; constructor; assumption. Qed.

Lemma vnote_dA_eq : forall fold l (d : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA fold l d
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d fold l d.
Proof. reflexivity. Qed.

Lemma mf_alloc_stepA : forall (d : DS) k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) k).
Proof.
  intros d k K P. destruct d. cbn in K, P.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** the same over any block list (the block list is not an mf field: inflateBackInit_'s grant) *)
Lemma mf_alloc_stepbA : forall (d : DS) bl k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d bl) k).
Proof.
  intros d bl k K P. destruct d. cbn in K, P.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a new z-table and block list change no mf field (zput's window, inflateBackEnd's block removal) *)
Lemma mf_tbA : forall (d : DS) t bl,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d t) bl).
Proof.
  intros d t bl P. destruct d. cbn in P.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a block of the arena list and a block of LBL are distinct heap blocks (11-15 lba_neq24,    ) *)
Lemma lba_neqA : forall F (LA LBL : list ablk3) x y, List.NoDup (AM.LBa F LA LBL) -> In x LA -> In y LBL ->
  to_ablock x <> to_ablock y.
Proof.
  intros F LA LBL x y ND Hx Hy. unfold AM.LBa in ND. apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND.
  apply List.NoDup_app_remove_l in ND.
  exact (nodup_app_apart24 (map to_ablock LA) (map to_ablock LBL) _ _ ND (in_map _ _ _ Hx) (in_map _ _ _ Hy)).
Qed.

(** sc_win's payload block is the 4th from the arena's end, outside the payload arena (11-15 pay_arena_app4,    ) *)
Lemma pay_arena_app4A : forall (LA0 : list ablk3) x1 x2 x3 x4,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA (LA0 ++ [x1; x2; x3; x4]) = LA0.
Proof.
  intros LA0 x1 x2 x3 x4. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

(** the arena part of a NoDup heap list is NoDup (11-15 lba_LA_nodup24,    ) *)
Lemma lba_LA_nodupA : forall F (LA LBL : list ablk3), List.NoDup (AM.LBa F LA LBL) -> List.NoDup (map to_ablock LA).
Proof.
  intros F LA LBL ND. unfold AM.LBa in ND. apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND.
  apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_r in ND. exact ND.
Qed.

(** a byte of a zero shadow run off the image: Some 0 (11-15 shz0_byte24,    ) *)
Lemma shz0_byteA : forall (m : word -> option byte) P len x,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m P len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x
    < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P
      + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) ->
  AddrAU.img_hi <= x -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x SZ Hx HI. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at in SZ. destruct SZ as (H0 & H1 & H).
  rewrite repeat_length in H1.
  pose proof (H (Z.to_nat (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)) ltac:(rewrite repeat_length; lia)) as E.
  rewrite Z2Nat.id in E by lia.
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P
           + (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)) with x in E by lia.
  rewrite nth_error_repeat in E by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd in E.
  destruct (m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) as [b|] eqn:Em; [exact E|].
  rewrite ref_seg_rom_none in E; [discriminate E|]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. right. exact HI.
Qed.

(** sc_win's payload block lies in the library arena (11-15 lib_arena_app4A,    ) *)
Lemma lib_arena_app4A : forall (LA0 : list ablk3) b4 b3 b2 b1, In b4 (AM.lib_arenaA (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros LA0 b4 b3 b2 b1. unfold AM.lib_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app_2. cbn [firstn]. apply in_or_app. right. left. reflexivity.
Qed.

(** four junk bytes as a C4 word (PSpFrame.junk8_C8's 4-byte twin) *)
Lemma junk4_C4A : forall bs : list byte, length bs = 4%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk bs))] = bs.
Proof.
  intros bs L. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4. rewrite app_nil_r.
  assert (R : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk bs < 2^32).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as N.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_le_to_Z_le_val in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.le_val_range (map bv_unsigned bs)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk. rewrite <- L.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.Z_to_le_bytes_to_Z.
Qed.

(** the scratch blocks' tail of LA, read twice (11-15 scr_tail_eq24,    ) *)
Lemma tail4_eqA : forall {T} (l l' : list T) a b c d a' b' c' d',
  l ++ [a; b; c; d] = l' ++ [a'; b'; c'; d'] -> a = a' /\ b = b' /\ c = c' /\ d = d'.
Proof.
  intros T l l' a b c d a' b' c' d' H.
  replace (l ++ [a; b; c; d]) with ((((l ++ [a]) ++ [b]) ++ [c]) ++ [d]) in H by (rewrite <- !app_assoc; reflexivity).
  replace (l' ++ [a'; b'; c'; d']) with ((((l' ++ [a']) ++ [b']) ++ [c']) ++ [d']) in H by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in H. destruct H as [H E4]. apply app_inj_tail in H. destruct H as [H E3].
  apply app_inj_tail in H. destruct H as [H E2]. apply app_inj_tail in H. destruct H as [_ E1].
  auto.
Qed.

(** V's place: in target_run's fake frame, in one of the two fake areas (    of          's AU_A00_core.au0_vplA) *)
Lemma au24_vplA : forall {rc : runConstT} F, actx_okA F ->
  (AddrAU.img_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP).
Proof.
  intros rc F AOK.
  destruct AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & (cf & INF & VSZ) & _).
  pose proof (FKA _ INF) as VBK. cbn [AB.ab_addr AB.ab_size] in VBK.
  unfold AB.ablk, AB.AIMG_HI in VBK. unfold AB.KLS in *.
  unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
Qed.

Lemma AU24_ENTRY_arm : W24.AU_IB_ENTRY = A_ARM_ENTRY 24.
Proof. vm_compute. reflexivity. Qed.

(** the two operand reads keep the tables *)
Lemma flag_choice_dt : forall d : DS,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t
    (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD
            (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d))))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d.
Proof.
  intros d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flag_refill,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA.
  destruct d; cbn.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; cbn); reflexivity.
Qed.

(** a client block lies in LowMem or HighMem (11-15 A24A.v l.114 amem_of_ablk24, any size,    ) *)
Lemma amem_of_ablkA : forall {rc : runConstT} B n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk B (B + n) -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng B n.
Proof.
  intros rc B n H N0. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
  lia.
Qed.

(** a byte outside a one-window munch keeps its read and its writability *)
Lemma rd_keep_munch1 : forall {rc : runConstT} (m m' : mem) l h x,
  munch [(l, h)] m m' -> wmono psegs m m' -> 0 <= x < 2^64 -> ~ (l <= x < h) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x.
Proof.
  intros rc m m' l h x MU WM R NX. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq.
  - apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [exact NX| exact I].
  - apply WM.
Qed.

(** the D-level bind of an evaluated pure step over the AU ImplA (the ASan A_Vchk_lib's implMDA_bind_evalA,    ) *)
Section PureAU.
  Context {rc : runConstT}.
  Lemma implMDA_bind_evalAU : forall {A B} RNG (m0 : MDA A) (k : A -> MDA B) (d : DS) (a : A) (d' : DS) st Q ms,
    m0 d st = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret (a, d') st ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (k a d') st Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD m0 k d) st Q ms.
  Proof.
    intros A B RNG m0 k d a d' st Q ms E H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mbind in *. rewrite E.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.mret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ITree.ebind fst snd]. exact H.
  Qed.
End PureAU.

Section ArmAU24.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (LRA.librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the arm-family equation (11-15 A24A.v l.300) *)
  Hypothesis Z24 : zstepD 24%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_inf_back
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  (** the librep laws at LIB (11-15 l.302-309) in acct_post_r2's names, the image laws as ONE record (l.310-324) *)
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIB.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIB.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  (** the sites (11-15 l.332-338): stage, note, infback.c's three calls, and the arm's own reads / memsets *)
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIB hp AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis zib_libA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2.zib_libA_r2_stmt AI RESV.
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_flag_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.
  Hypothesis memsetA_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
  (** the accounting tail entered at its rc clamp (+0x35e4, where au24_x falls through;                   ) *)
  Hypothesis acct_post_clamp_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIB hp AI glob_shzA.
  (** the allocator / inflateBack laws (11-15 l.342-358), AU names *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Hypothesis IBTAB_A : forall m, mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_LENFIX_A 2048
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_DISTFIX_A 128
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_ORDER_A 38
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m AddrAU.d_inflate_table__lbase 62
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m AddrAU.d_inflate_table__lext 62
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m AddrAU.d_inflate_table__dbase 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m AddrAU.d_inflate_table__dext 64.
  (** the library's fine laws (11-15 l.362-369) *)
  Hypothesis TFP : LRA.TREP_FP_A trepA tfpA.
  Hypothesis TAR : LRA.TREP_ARENA_A trepA tfpA.
  Hypothesis SDF : LRA.SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : LRA.SREP_INF_FRAME_A srep_infA.
  Hypothesis TRF : LRA.TREP_FRAME_A trepA tfpA.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LRA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    LRA.librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA.
  (** the window laws (11-15 l.372-374; D17b/DUAU/Tr2/ZtWinA,             ) *)
  Hypothesis TREP_WIN_GET_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_GET_A trepA.
  Hypothesis TREP_WIN_SET_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_SET_A trepA tfpA.
  Hypothesis TREP_WIN_TFP_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_TFP_A tfpA.
  (** the RELRO cells' laws the library-call close reads (as          's A1_zcloseA, AU RelroLawsA) *)
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.

  (** after the two reads (dsl_u8, dsl_flag): V's pc / bits words and the reads' stack window changed; the model moved to d'
      (dkeepA), V's record to c' (same arena head and handles) — AU_A00_core.au0_minv_u32's form (   ), the windows of
      dsl_flag_specA_r2's post *)
  Lemma au24_minv_readsA : forall F RNG (d d' : DS) s m m1 c c' LA LBL errv,
    actx_okA F -> AM.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] m m1 -> wmono psegs m m1 ->
    mem_inv psegs m1 -> stk psegs m1 (ac_lo F) (ac_sp F) -> VmCells.VAT psegs m1 (V_A F) c' ->
    VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> VmRepA.vm_wf d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.dkeepA d d' ->
    VmCells.mv_arena c' = VmCells.mv_arena c -> VmCells.mv_h c' = VmCells.mv_h c ->
    MemInvAc LIB hp AI glob_shzA F RNG d' s m1 c' /\ presFA AI F (winVA F) m m1.
  Proof.
    intros F RNG d d' s m m1 c c' LA LBL errv AOK MO MU WM MI1 ST1 V1 REL1 WF1 DK EAR EH.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    fold (AM.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    pose proof (au24_vplA F AOK) as VPL. unfold AB.KLS in VPL.
    pose proof DK as (EP & EC & EFE & EHd & ET & EA & EB & ES & EN & _).
    set (W := [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)]) in MU.
    assert (WA : AM.warmA F W []).
    { subst W. apply AM.warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply AM.warmA_cons_V; [lia| unfold A_V_SIZE; lia|].
      apply AM.warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply AM.warmA_nil. }
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in VPL.
      repeat split; try exact I; lia. }
    assert (SO1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)).
    { eapply (AH.stdout_file_munchA W m m1); [exact SO| exact MU| exact WM| |]; apply DIMG; lia. }
    assert (SZ1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m1 (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU|].
      rewrite repeat_length, AM.nshz_val by (unfold ARM_STACK_A in *; lia).
      subst W. cbn [disjoint_from]. rewrite AM.shadow_of_div.
      unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
      clear - VPL ALO ALS AR A32 AAB AB47.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (INV : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)) (AM.LBa F LA LBL)) by (apply AM.In_LBa_fk; exact INF).
    assert (SCR1 : scratch_okA m1 d' LA).
    { eapply (AH.scratch_okA_munchA W m m1 d d' LA); [exact SCR| exact ET| exact MU| exact WM| | | | |].
      1-4: apply DIMG; lia.
      intros [[pb A0] k] Hb. unfold ab3_addr, ab3_size. cbn [fst snd].
      assert (INH : In (to_ablock (pb, A0, k)) (AM.LBa F LA LBL))
        by (apply AM.In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INH INV ltac:(discriminate)) as DB.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP INH) as (BB1 & BB2 & BB3).
      cbn [AB.ab_addr AB.ab_size to_ablock fst snd] in DB, BB1, BB2, BB3.
      subst W. cbn [disjoint_from]. unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A in *.
      repeat split; try exact I; lia. }
    split.
    - apply (AM.minvc_close_armA LIB hp AI glob_shzA LRF LRV GSF ACIF ACIB
               F RNG d d' s s m m1 W [] c c' LA LBL errv MO AOKs MU WM WA);
        [ intros iv [] | exact MI1 | exact ST1 | exact SO1 | reflexivity | exact SZ1 | exact SCR1 | exact V1
        | exact REL1 | exact WF1 | exact EAR | exact EH | exact EA | exact EHd | exact ET | exact EB | exact EP | exact EC
        | exact ES | exact EN ].
    - exact (AM.presF_armA AI F RNG s LA LBL m m1 W [] HP AOKs MU WM WA (fun iv H => match H with end)).
  Qed.

  (** the arm's footprint facts under a larger footprint *)
  Lemma fpA_leA : forall F R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le R R' -> fpA F R -> fpA F R'.
  Proof.
    intros F R R' LE (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
    assert (M : forall lo n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n)
      by (intros lo n H; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact H]).
    split; [exact (M _ _ P1)|]. split; [exact (M _ _ P2)|]. split; [exact (M _ _ P3)|]. split; [exact (M _ _ P4)|].
    split; [exact (AF.afake_rng_mono _ _ _ LE P5)|]. split; [exact (M _ _ P6)|]. split; [exact (M _ _ P7)|].
    split; [exact (M _ _ P8)| exact (M _ _ P9)].
  Qed.

  (** arm 24's own writes in target_run's fake frame: st [fr+256, +368), c [fr+400, +448) and their shadow bytes (the
      redzone between them and the rest of the locals band untouched), and V; not the real frame's scratch words *)
  Definition U24 (F : actxA) (a : Z) : Prop :=
    (ac_fr F + 256 <= a < ac_fr F + 368) \/ (ac_fr F + 400 <= a < ac_fr F + 448)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32 <= a
        < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50 <= a
        < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56).
  Definition winA24 (F : actxA) (a : Z) : Prop := winVA F a \/ U24 F a.
  Lemma winA24_ArmSh : forall F a, winA24 F a -> BA.winArmShA F a.
  Proof.
    intros F a [X|[X|[X|[X|X]]]]; [left; left; exact X| | | |];
      first [ (left; right; right; right; right; right; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS; lia)
            | (right; lia) ].
  Qed.

  Lemma outside_subU : forall W (U : Z -> Prop) x, Forall (fun iv : Z * Z => forall y, fst iv <= y < snd iv -> U y) W ->
    ~ U x -> outside W x.
  Proof.
    intros W U x H NU. induction W as [|[l h] W IH]; cbn [outside]; [exact I|].
    apply Forall_cons_iff in H. destruct H as [H0 H1]. cbn [fst snd] in H0.
    split; [intros Hx; apply NU; exact (H0 x Hx)| exact (IH H1)].
  Qed.

  (** a band write inside U24 is a presFA over winA24 (ArmBandA's presFA_band_core, at the narrower window) *)
  Lemma presFA_band24 : forall F RNG s LA LBL m0 m m' W,
    AHEAPa (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (AM.LBa F LA LBL) m0 -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> BA.bandA F W ->
    Forall (fun iv : Z * Z => forall y, fst iv <= y < snd iv -> U24 F y) W -> presFA AI F (winA24 F) m m'.
  Proof.
    intros F RNG s LA LBL m0 m m' W HP AOK MU WM BW WU a Ha HC. split; [| intros X; apply WM; exact X]. apply MU.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (BA.shbA_bounds F AOK) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8).
    destruct (BA.frA_facts F AOK) as (cf & INFr & FSr & FBr & F8r).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply (BA.band_outside F W a BW); unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
    - eapply disjoint_outside; [eapply (BA.band_disjoint_blk AI F RNG W s LA LBL m0 AOK BW HP b a 1)| ]; try lia.
      apply in_or_app; left; exact Hb.
    - apply (outside_subU W (U24 F) a WU). intros X. apply NW. right. exact X.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (AMI.AI_aci_img AI iv Hiv) as HI1. pose proof (AMI.AI_aci_lo AI iv Hiv) as HI0.
      unfold AB.AIMG_HI in HI1.
      eapply disjoint_outside; [apply (BA.band_disjoint_img F W AOK BW a 1); lia| lia].
    - apply (outside_subU W (U24 F) _ WU).
      assert (A0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [X|(b & Hb & Hr)]; [unfold ARM_STACK_A in *; lia|].
        pose proof (FKA _ Hb) as FK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in FK. lia. }
      assert (NU : ~ U24 F a') by (intros X; apply NW; right; exact X).
      unfold U24 in NU |- *. rewrite !AM.shadow_of_div in *. pose proof (AM.div8_bounds a') as D8.
      unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
      clear - NU D8 F8r FBr FSr A0. lia.
  Qed.

  (** a slot word of the real frame rides through a presFA over winA24 (it is a client address at / above sp) *)
  Lemma slot_carryA : forall F m m' k v, actx_okA F -> ac_s1 F = ac_sp F -> presFA AI F (winA24 F) m m' ->
    (0 <= k /\ k + 8 <= 112 \/ 176 <= k /\ k + 8 <= 232 \/ 240 <= k /\ k + 8 <= 360 \/ 368 <= k /\ k + 8 <= 504) ->
    rw_cells psegs m (ac_s1 F + k) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v] ->
    rw_cells psegs m' (ac_s1 F + k) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v].
  Proof.
    intros F m m' k v AOK S1 PF K C.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF| |exact C].
    intros a Ha. change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v])) with 8 in Ha.
    pose proof (BA.shbA_bounds F (actx_okA_site F AOK)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    pose proof (au24_vplA F AOK) as VPL. pose proof (@ATOP_lo rc) as AL.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_stk; [lia|].
    unfold winA24, winVA, U24.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
    unfold A_V_SIZE, AB.KLS in *. lia.
  Qed.

  (** cells of the real frame [sp, sp + 536) ride through a call whose frame rule keeps the client addresses outside
      X, when X misses the real frame *)
  Lemma stk_keepA : forall F (m m' : word -> option byte) LB (X : Z -> Prop) A cs, actx_okA F ->
    (forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI LB (ac_sp F) a -> ~ X a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
           wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    (forall a, ac_sp F <= a < ac_sp F + 536 -> ~ X a) ->
    ac_sp F <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= ac_sp F + 536 ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F m m' LB X A cs AOK ZP NX A0 A1 C.
    pose proof (BA.shbA_bounds F (actx_okA_site F AOK)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    apply (rw_cells_keepA m m'); [| exact C]. intros a Ha.
    apply ZP; [lia| left; lia| apply NX; lia].
  Qed.

  (** a slice of a heap block of the list: everything the zlib contracts ask of a buffer there (11-15 A24A blk_win24 and
      blk_all24,    , at the AU allocator interface) *)
  Lemma blk_allA : forall L RNG st LB (m : word -> option byte) p A n P len,
    AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A <= P -> 0 < len -> P + len <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P len /\ AddrAU.img_hi <= P
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P)
         (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.win_shA RNG P len /\ A mod 16 = 0.
  Proof.
    intros L RNG st LB m p A n P len HP IN H1 H2 H3.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMI.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & RA & RS & ASH & WR & _ & (RLO & RHI & RL & RH & RLA & RHA & RRS & RWS)).
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RRS, RWS.
    rewrite !Z.shiftr_div_pow2 in RRS, RWS by lia. change (2 ^ 3) with 8 in RRS, RWS.
    assert (RLHI : RLO + 64 <= RHI) by (clear - RLA RHA NB; lia).
    destruct (AH.blk_rng_subA AI L RNG st LB m p A n P len HP IN H1 H3 H2) as (R1 & R2).
    split.
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m A n P len ASH);
        [clear - ABK; lia| clear - ATP AH; lia| clear - A16; Z.div_mod_to_equations; lia| exact H1| exact H3| exact H2]. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
        clear - ABK ATP H1 H2 H3 AH. lia. }
      split; [unfold AB.AREQMAX in NB; lia|].
      exists RLO, RHI. split; [clear - RL; Z.div_mod_to_equations; lia|]. split; [clear - RH; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      replace (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz RLO (RHI - RLO))) with ((RHI - RLO) / 8).
      + replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of RLO) with (2147450880 + RLO / 8)
          by (rewrite AM.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; lia).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with psegs in RWS. exact RWS.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - RLHI; Z.div_mod_to_equations; lia). clear - RL RH RLHI. Z.div_mod_to_equations. lia. }
    split.
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      clear - ABK ATP H1 H2 H3 AH. lia. }
    split; [clear - ABK H1; lia|].
    split; [exact R1|]. split; [exact R2|].
    split; [| exact A16].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.win_shA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RRS| |];
      rewrite !AM.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
      clear - RL RH RLA RHA H1 H2 H3 RLHI; Z.div_mod_to_equations; lia.
  Qed.

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** pscratchA at the join: the real frame's scratch words and their shadow ride presFA over winA24 (AU_A21_libF's
      pscratchA_presFA sentences); the locals band from its pieces (st and c as the arm left them, the rest kept); its
      shadow from the re-poisoned middle and the kept ends *)
  Lemma pscratch_rebuildA : forall F m m' jst jc, actx_okA F -> ac_s1 F = ac_sp F ->
    presFA AI F (winA24 F) m m' -> pscratchA F m ->
    rw_cells psegs m' (ac_fr F + 256) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 jst] ->
    rw_cells psegs m' (ac_fr F + 400) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jc] ->
    rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_closed) ->
    pscratchA F m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AU_A24_proof ()) [] "#;u?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000g001HS1!s-$kS11g002IS12Q!s%1g002nS13O1O1S14O1S15O1S16O1S17O1S18O1O1g003SQ10Q11Q!sG%9O1S1:O1pB1000S1;Q1;g0045S1<Q1:O1S1=Q1=g004Up,2rcf4O2g005nS1>g006HS1?g006fS1@f5!t1$8<S1Af5O1O3g009R!s^$p,2AIf6g00:iS1Bf6O1f5f4O6g00<OS1Cf7f6!t%$=iS1Dg00?4S1E!sX$@DS1Fg00@aS1Gf8!t3$B7S1H!uv'8O1S1IO1S1JO1S1K!sn$BUS1Lg00C5S1Mg00D?S1Ng00EIS1OQ!s%~!s%~!s%~!s%^g00EhS1P!z<%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1!s$AS1\!s1,]O!sTD^!s1,_!sL=`!sA;!s$kS1af5!zJ$FGS1bQ1MO1O3O4Q1DQ1Ef7Q1FQ1Gf9O1Q!{2,!~,&FgS1c!s7'cQ!~9'dO1S1e!s2%f!t6,gO2Q1LQ1MQ1NQ1^f5O2Q!t?58Q!|U$GLS1hQ1Gf:O1!tI&7O1S1i!ty$HeS1jg00JIS1kO1O4f3Q1Cf;f:!sE$L1S1lg00LLS1mQ!~{$!t+&<!uE$@f=!}V$LfS1n!td0`f0!td/S1oO4i201jpB012!sB$lQ!sz@N=S1p!sz0W!sz3qO4!suLOTS1rO2Q!s[PPkS1s!tR0]!tR3t!suFG!su&RBS1u!su0O!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%%aO1!s$~!s$~!s$KS1v!sKE!s$~!s$~!s$~!s$~!s$US1w!#;'2x!#;'1DQ1Ef;Q1FQ!#?B$<O!#?B&4O1S1yO2g00S^S1zO4Q1lg00U;S1{!s\,@f<O1Q1nO2S1|!s_$8O1S1}!sU'VOS1~!sU&|Q!s>&Q!sh6pO2S20!sh$5O1S21!sP&!sc&20Q!s9+!sc5rO2S22Q!s[42!s[?sO2S23Q1iO4!sX,!s6%O2!s$9Q1Cf=f;O2f0!#>_2>!t%&?!v,'24Q1o!#?:??!sY&@!uv+5!#@dB!sY0!ul$6!sYP!uj$7Q!#@{A!sY%G!sY%uO2Q!yN9>!yN,?!yN%yO2Q!yA&!w8&>Q24!xe,~!s95{!v[4!v$$8!x;2>Q!s9/!s[5!v&$9!s[59!s[?!v+$:!xp/>Q!s6&!xp=!vL4@!sy&A!u3&!wWC!sV0r!sVRsO2!x+C!sV%G!sV%!x+=?!x+,@!x+;!yR0!{;$;!x;2?Q!s9/!s[&25!wO2!s91!sL'6!sL56!sL57!wf/!s6+!wd;CfAf?!}V7B!uA&C!yy+<!w?CC!sY&D!yw+=!sYP!yu$>!wuC!sY%G!sY%!wu=B!wu,C!wu;!uZ0!wu$?!wu2BQ!s9/!s[&2<!wO2!s91!t%5!v&$@!s[5@!s[?!v+$A!x;/BQ!s6&!x;;!vJ4D!sw&E!|IJ!sV0!|IF!sV%G!sV%!wR=C!wR,D!wR;!xx0!wR$B!wR2CQ!s9/!s[5!zc$C!w+2CQ!s9/!s[&2=!sL5=!sL5>!wC/!s6+!wA9CfEfC!|V7F!tq&G!xw+D!wLCG!sY&H!xu+E!wOC!sY%G!sY%!wO=F!wO,G!wO;!u#0!wO$F!wO2FQ!s9/!s[5!wO$G!w%2FQ!s9/!s[&2D!sL5D!sL4!t%-!v+$H!w^/FQ!s6&O!{yIH!su&I!{IJ!sV%G!sV%!vx=G!vx,H!vx;!xF0!vx$I!vx2GQ!s9/!s[5!vx$J!vR2GQ!s9/!s[5!z3$K!s[5K!s[42E!vx/!s6+!vv7CfIfG!{V7J!tI&K!wu+L!w%CK!w%&L!w%AJ!w%,K!w%;!tL0!w%$M!w%2JQ!s9/!s[5!w%$N!vL2JQ!s9/!s[5!w%$O!s[5O!s[42L!w%/!s6+!zyHL!vF&M!vFAK!vF,L!vF;!sJ%@!w9%!vF$P!vF2KQ!s9/!s[5!vF$Q!ui2KQ!s9/!s[5!vF$R!s[5R!s[?!y[$S!vU/KQ!s6&!zV7MfK!zV7N!v[&O!v[AN!v[,O!v[;!sJ%@!sq%!v[$T!v[2NQ!s9/!s[5!v[$U!u~2NQ!s9/!s[5!v[$V!s[5V!s[?!v[$W!v[/NQ!s6&!z08!u{$O!u{,P!u{;!sJ%@fP!u{+X!u{2OQ!s9/!s[5!u{$Y!uF2OQ!s9/!s[5!u{$Z!s[5Z!s[?!u{$[!u{/OQ!s6&!yV5QfO!yV%!v%$Q!v%,R!v%;R!t:&S!v%+\!v%2RQ!s9/!s[5!v%$]!uL2RQ!s9/!s[5!v%$^!s[5^!s[?!v%$_!v%/RQ!s6&!x|6!sf$S!sf&T!uU+`!uU2SQ!s9/!s[5!uU$a!tx2SQ!s9/!s[5!uU$b!s[5b!s[?!uU$c!uU/SQ!s6&!xV3UfS!xV%!sl$U!sl&V!u[&!uX2V!sE&W!sE4{!sE4!ud$d!u/2VQ!s9/!s[5!ud$e!s[5e!s[?!ud$f!ud/VQ!s6&!x94!sE$W!sd&X!u=9!sE0!u=$g!t`2WQ!s9/!s[5!u=$h!s[5h!s[?!u=$i!u=/WQ!s6&!wy1YfW!wy%!sK$Y!sj&Z!uC9Z!sE&[!uC+j!tf2ZQ!s9/!s[5!uC$k!s[5k!s[?!uC$l!uC/ZQ!s6&O!|k6[!sb&\!tt+m!t?2[Q!s9/!s[5!tt$n!s[5n!s[?!tt$o!tt/[Q!s6&!w7/]f[!|2-]!sh&^!tz&!tB2^!sE&_!sE4{!sE4!u'$p!sg4!s9/!s[5!u'$q!u'/^Q!s6&!{Q5_!s`&`!t\9!sE0!t\$r!t\2_Q!s9/!s[5!t\$s!t\/_Q!s6&!v_,af_!zp-a!sf&b!tb9b!sE&c!tb+t!tb2bQ!s9/!s[5!tb$u!tb/bQ!s6&!z73c!s^&d!t;+v!t;2cQ!s9/!s[5!t;$w!t;/cQ!s6&!uu'efc!yV-e!sd&f!tA&!t>2f!sE&g!sE4{!sE4!tJ$x!tJ/fQ!s6&!xu1g!s\&h!s{9!sE0!s{$y!s{/gQ!s6&!uE%ifg!x<-i!sb&j!t%9j!sE&k!t%+z!t%/jQ!s6&!w[/k!sZ&l!sZ+{!sZ/kQ!s6+Cfmfk!vz-m!s`&n!s`&!s]/n!sB&o!sB/g00Wd!$:J$pfkO3g00YBS2|!s9&!t%$!s4'q!tr&>Q1?g00Z]S2}Q1AfrO1Q!$/v%[=S2~O3!#o'$[[S30!$0T$\7S31!sl$O!$1u2Q1J!#q-%32O1S33O1S34O2S35g00]BS36frO1!tJ%!sv$Q!s8%g00^XS37O2!tS&!sI/!te'!t9/c!s%$6O!#rJ-38!u-$`4S39!sj0!s5%g00aJ!sl'!$3\$3:!s6$c!s%-!sB,;O1S3<O1S3=O1S3>O1S3?O2S3@!vZ-Q2}Q1G!vU+Q!vP,agS3Ag00b>S3BQ3Bg00b^Q1?O2!s'$S3Cg00cjS3D!tk&eAS3E!u-$3!ur'A!sA&fWS3Fg00h1S3!t;$!uS&g00iFS3H!wT$g00j^S3IQ!sI'S3J!w$$Jg00l9S3KO2!tk'mYS3LQ3AQ3Lf0g00o5S3Mfs!tJ$!su+10KS3Nf1O1!sm$!s0$g011fS3Of!tQ$O3S3P!$Ax$i211bpB1121!v;$mQ1?!s%$l!t5%g013AS3Qg014]S3Rf0O1Q1Gfs!sz$69S3Sf0!tN%!tW+!z/%17[g0193S3TO2S3UQ!sP&2S3VO2i221cpB012!#3'%3AQ1<Q1?O1Q1L!{D$1:LS3W!s4%!y\-!x^+!s/+2!xv1!s5+5O1S3X!vq%YO1!s$=Q1b!tH$O3O3S3Zg01;jS3[!wX-\!xK&!ts2Q3W!sb,S3]Q!sO&g01=BS3^g01>ZS3_!z#$3T!|+,!}52!s%;!ub2!s2%eO1S3`O1S3!$'QGS3bQ!tP%!}v0!tb-!},'g01?nS3c!un+!#A]+!s$7Q1Cfsfq!#5Q$!|c+Aft!|c2!~%$5Q36fu!#3J3uO1Q!#3E&u!#3E3!sD$8!tp%u!~w1!sA$!~06u!tK4AQ3CQ3D!sX%E!sn$!}_-!s<$FQ3!s`$!t1+!|Y%Q!}K%!s?$S3d!u%$dQ!}F+Q!}A,Q3Mfv!{c%!|f&!|a>Q3QQ!|W,vO1Q!|R/!sm&VO2!|+:3ZQ!zY%!tf&e!zY43]Q!s<+^Q3_!u[%!z<,!y#%!wS3!sM-!w5+!xz%u!xzG!xU-v!xU4v!xU-v!xU4v!xU-v!xU1v!xU:v!xU<!sX$E!ve&!xU+v!xU+v!xU;!s?$S3f!u%$f!xU<w!xUYw!xU2w!xUL!tf&g!xU8g!xU/v!xU7!wS3!sM-!w5+!xU%v!xUCQ1Cfwfu!~O$!x[+x!x[4y!x[-y!x[4y!x[-y!x[1y!x[:y!x[<!sX$E!sn$!x[-y!x[+y!x[;!s?$S3h!u%$h!x[<z!x[Yz!x[2z!x[L!tf&i!x[8i!x[/y!x[7y!x[4y!x[-y!x[-y!x[E!xA-z!xA-z!xA4z!xA-z!xA1z!xA:z!xA<!sX$E!vQ&!xA+z!xA+z!xA;!s?$S3j!u%$j!xA<{!xAY{!xA2{!xAL!tf&k!xA8k!xA/z!xA7z!xA4z!xA-z!xA-z!xAAQ1Cf{fy!}t'!xG%|!xG-|!xG4}!xG-}!xG1}!xG:}!xG<!sX$E!sn$!xG-}!xG+}!xG;!s?$S3l!u%$l!xG<~!xGY~!xG2~!xGL!tf&m!xG8m!xG/}!xG7}!xG4}!xG-}!xG-}!xGC!wy-~!wy-~!wy1~!wy:~!wy<!sX$E!v1&!wy+~!wy+~!wy;!s?$S3n!uO$n!wy;p+01@!w|X!s`&!x#/!ss-!x&F!to&o!x&8o!x&/~!x&7~!x&4~!x&-~!x&-~!x&?Q1C!u,$f}!}L-1Ap+01A!x6,!s5&!x9-p+01B!x<9!sA'!x?8!s^+E!s0&!xE-!sB+FQ3!sl'!xK8!sB+S3p!us$p!xN?C!xN\C!xN5C!xNK!tr-q!xQ8q!xQ-!up+!xT2!sk'!xW0!sS0!wP+!x]'!vV-!x`;!x1-C!x1=C!x1?C!x1+C!x14C!x1/C!x1>!sB$S3r!uM$r!x1?D!x1\D!x15D!x1O!tr&s!x18s!x12C!x1:C!x17C!x11C!x11C!x1=!}i&!|Y&!#G0&!sk$E!x==F!x=?F!x=+F!x=4F!x=/F!x=>!sB$S3t!uY$t!x=?G!x=\G!x=5G!x=O!tr&u!x=8u!x=2F!x=:F!x=7F!x=1F!x=1F!x=?!wr4G!wr?G!wr+G!wr4G!wr/G!wr>!sB$S3v!u6$v!wr?H!wr\H!wr5H!wrO!tr&w!wr8w!wr2G!wr:G!wr7G!wr1G!wr1G!wr;!}/&Hp!x?$!#\b0!s`$I!w~?J!w~+J!w~4J!w~/J!w~>!sB$S3x!uB$x!w~?K!w~\K!w~5K!w~O!tr&y!w~8y!w~2J!w~:J!w~7J!w~1J!w~1J!w~=!wP1K!wP+K!wP4K!wP/K!wP>!sB$S3z!tl$z!wP?L!wP\L!wP5L!wPO!tr&{!wP8{!wP2K!wP:K!wP7K!wP1K!wP1K!wP9!|N&L!ws%2f0!w\0M!w\+M!w\4N!w\/N!w\>!sB$S3|!tx$|!w\?O!w\\O!w\5O!w\O!tr&}!w\8}!w\2N!w\:N!w\7N!w\1N!w\1N!w\;!w/-O!w//O!w/>!sB$S3~!tK$~!w/?P!w/\P!w/5P!w/O!tr%40!w/7!s<+!w/'O!w/:O!w/7O!w/1O!w/1O!w/7!{c&P!wP%!#N&&!w;$Q!w;/Q!w;>R!uG%1Q1FQ41!w;?S!w;\S!w;5S!w;O!tr&2!w;82!w;2R!w;:R!w;7R!w;1R!w;1R!w;9!vd6S!tp%3!vd$3!vd?T!vd\T!vd5T!vdO!tr&4!vd84!vd2S!vd:S!vd7S!vd1S!vd1S!vd5!zw&T!w'%!zw$!vp3U!t|%5!vp$5!vp?W!vp\W!vp5W!vpOV!tr%6!vp86!vp2V!vp:V!vp7V!vp1V!vp1V!vp7!v86X!v8\X!v85X!v8OW!v8%7!v887!v82W!v8:W!v87W!v81W!v81W!v83!z$&X!vU%!z$$!vD3Z!vD\[!vD5[!vDOZ!vD%8!vD88!vD2Z!vD:Z!vD7Z!vD1Z!vD1Z!vD5!ueG\!ue5\!ueO[!ue%9!ue89!ue2[!ue:[!ue7[!ue1[!ue1[!ue1!y%&\!v$%2!$Z$%!uqA^!uq5^!uqO^!uq%:!uq8:!uq2^!uq:^!uq7^!uq1^!uq1^!uq3!u`D`!u`5`!u`2!v_&`!t/%2f1!sw@b!sw5b!sw+!s]31!s]+c!s]%1!s]-c!s2%0Q!$64$!#@b%!tZ$d!s}%!#Iv&!su'3!su+e!su%3!su-e!su14O1O2f=!s`&5!s`+g!s`%5O1O3S4;f!v~$!#:L&NQ4;O1S4<Q1FQ4<Q3O!s7$O2O3g01AJ!sM$p+01hff!xT$g01C0S4=g01CLS4!%&P+!sK$!y<%?Q1y!}L'!xY%4!$884!%Jj'4@O1S4A!s2%BO1S4CO2g01DmS4D!y[/!t2,!t$-!s;+!$?w2!$8i-S4EO2Q!$A]'!s{,5Q36!s{6!s;+!$7x533O1S4F!t'/GO2!#F4%!tk3!s;'!#mJ-!sJ%30!s5,Q3@!#4{-!vY'4=Q!v~2i!t>%H!v~5HQ4CO2Q!vO7i!vO7iO1Q!v3Ci!v37!s_$!ug,i!ug7i!ug1i!ug1i!ug6!{l&j!v/%2f0!us6kO!$aT&!t@0!sE'l!sE$!u|<l!u|7l!u|Fl!u|7l!u|1l!u|7l!u|1l!u|1l!u|8!uL4m!uLAm!uL7m!uLFm!uL7m!uL1m!uL7m!uL1m!uL1m!uL4!xH&n!uj%!#vM,!uX'o!uX@20!uX620!uXE!s_3!s;+!uX-!t'4!s;'!uX-!sJ&!uX'!sD%@!w|6!u$+1!u$71!u$F1!u$71!u$11!u$71!u$11!u$11!u$2!wX%22!uD%!#p9&!u4'3!u474!u4F4!u474!u414!u474!u414!u414!u44!ti15!tiF5!ti75!ti15!ti75!ti15!ti15!ti0!vu&!um&!{O-!tu$7!tuF8!tu78!tu18!tu78!tu18!tu18!tu2!tC19!tC79!tC19!tC79!tC19!tC19!tC-!v8&:!t[%!$?L-p+02;!tO7<!tO1<!tO7<!tO1<!tO1<!tO0!t+1=!t+1=!t+7=!t+1=!t+1=!t++!uS&>!tB%!$7'-p+02?!t81?!t87@!t81@!t81@!t8-!s^1!$,a02A!s^1A!s^&!tn&B!sr%!$-M12C!sj1C!sj1D!sj&g01FG!zu&!se$!$REI!s%Dc!s%:!sA>!s%'4AO1S4IO1S4J!#Bj+!#Br+K!s1,L!sF5!s$KS4M!}h/S4Ng01GUS4O!v,'1lQ4N!vQ$!$_k;!s%\!ut>KO1S4P!u7E!s$B2S4QO2S4Rg01HhQ3:Q3?O2S4SQ4=Q2~Q3:O2S4TQ30!s4$?O2!s?'@O2!#Vn$S4U!s/'V!sN'!s\$Wg01IPS4Xg01Il!t&%f1O3pB0000i232HapB0123S4YQ4WQ4X!sf'@O2S4Z!#Wv,3S4[g01JPS4\!zy&!#yN'!sZ%!s;+!s8,iO2S4]!s4&2}!sI&K!s^&!u6'!s+%Q4\!#7P%J!s~2!s;'O2Q!ss0!s>$L!sS&S4^!sv1g01KAS4_!sN&!tC'g01KbS4`!#{k%1iQ2~O3S4aO1S4b!s<'!t%,Fg01L;S4cQ1ig01LXS4d!tI2O2Q4^O2O3!tG+M5S4e!sL2!w}&!tz%f!#3Q%!u@/M!u@+g!sT%4g!vE0g01M\S4h!sU2Q4=!u<&2S4i!{t$!s7%!s~'N!s~+j!vr%4j!sT$!s~-NCS4k!sU2Q4a!v+&!ug+O!sp+l!vT$!sf,iS4m!sK2!sf,!tX+P!sf+n!s8,!sm-OOS4og01OkS4p!sZ4qeQ4qQ4_!y\&Q!t6+!w|+!s>$R!w|$Q!ww$!u1$!s<,!wr%!zF+!s:'S4r!x+,Q4e!sE2Q!wt3!sD$S!sc+sO2S4t!ww$s!ww0Q4h!sS2Q!wg3!sD$T!sq+u!wg&u!wg0Q4k!sP2!wb1!sA$U!sA'!w_,Q4m!sC3!wZ0!sA$V!tK+v!s8,!sh,oQ4p!sP4weQ4wf4g01Q<S4xg01QVS4yg01R<S4z!{M'!vY$eS4{O1S4|!vb6W!sx+}!{X&}!s_&f;Q4{O1!|46X!sZ+~O2S5!#Q]$!t>'S51f2Q4XQ4WfBf0f1O2i241!#5;$4Q4WQ4ZpB1124S52fCQ4xQ4yQ!u$%3:!u$%TeS53O1Q4U!yj$bg01R]S54O1Q1<Q54O1g01SIS55Q1?f1O2S56g01SgS57Q1?!sE$TES58g01TiS59!s;'UTS5:g01V3S5;Q5;g01VSS5<g01W3S5=Q!sQ&Q5:Q!sG$Q!sB%WS5>!$k}$XBS5?!s1&eS5@!to$!#;1,4B!#9M&S5AO2S5BQ!sK51!$l:'2Q3;O1S5CO1S5D!#:4-S5EO2S5FO3S5Gg01YHS5Hg01YoS5I!sw$3O2S5JO4g01ZRS5KO7g01[2S5LQ5;O1Q!uE9Q!u@$!tc&4!t2$MQ5HQ5JO4Q5KO7O8g01[T!sb,<O2S5Ng01\6f0f2Q!z+$\hS5Og01]HS5PO2Q1>Q!s6%hf0f2O2Q5PO3dg01^T!{R$~f1O3O4S5Qi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!yV$8Q1?Q!#CA$5AQ!v@%Rf0!}i&E!xy%S!#;y,8f0g01_3S5TfkO1ffO2i297__arith!t0$9i2:7__sat51!s7$:i2;!s7&0!s7$;i2<2z!sT%<i2=2H!sO%=i2>2H7!s2$>!tP%Q5TfeO1O2ei2?3H1!sO%?i2@3H1!st%@i2A2H9!s2$Ai2B2H8!s2$B!sn%i2C2H6!s2$Ci2D2H5!s2$Di2E2H4!s2$Ei2F2H3!s2$Fi2G2H2!s2$G!td'H2H!t:%Hi2I!uA%4!t3%Ii2J!s7&!tP%J!s+$;!s+$:i2K1H!s1$K!uE,T!#>4$!#=[&GO1Q2!s8$!#=V&21!#=V$5UO1S5V!#=V/H!#8X'21!#:c+H!sj&!#8X%!s:2!#8U/!sB0!#=V%2!xU$W!#4H5I!sO&S5X!sT%5X!s{&!#8],!sP0!sy$!u7$2S5Y!#8h%21!sy,J!sy+Z!y}%5Z!#8h4!sP0Q5U!#=L2K!sk+[!#8k2!sF0!sa,!#B;/!sa%\!s8,!sh,d!sM4]!se0M!s>+^!t`$!x5'!#?I+!#BO0OO!#=Q-l!wh/!#?<&!wh7!#?X+!#=?,4n!#9I%n!#=&4!s\$P!#=&:!sD$!#?D&S5_!w@&_!w@:Q!#=&7!sA$R!#=&9!sC1!#A^4!#?B'5`!s8,!w=5!#?<'!sb/!#?3'5aQ1?f5!#<60f0O2S5bQ4=f0!#<Y&=!#;M/!|%&5WeS5cO1S5d!sc,8!vq$f8!sK&S5eQ!#ri%!s%+LQ54g01`VS5fg01aBS5g!#:P$akS5h!s1%bT!s-%c5!#n@$2S5ig01cSS5j!sl$TO2S5kO3Q!sc$Q!s<&RO2S5l!s:1QO2S5mQ!t$$Q5i!s='OQ1P!t#%nO3S5oO3O3O3Q5f!sd1UO2S5p!s:'!sj+lO3S5q!s='mQ!sk%rO3O3g01d<S5s!sC'n!sq'PO2S5tO3S5ug01dhS5vO2S5w!vl$1bQ54O1O3S5x!#?+,eTS5y!sm$!s+%5Q1?f4O2S5zf2g01f2S5{Q1?O1O4f1!sL05O2S5|f3Q!sG+S5}O4S5~Q!#?m%Q58!#<q88!#?O9fPS60!sY9!#=cD!z1$61g01g4S62!s<&2~O2S63!#=s&6S64Q!#>`H!#?L$!#tP%2S65Q62Q!#A3&g[S66Q1?Q61!sP&3;O2S67O3!s`'2!s`+8O!tN+8!tK,!u{;h>S69!u{U63!#@U/S6:!uVBJg01hbS6;!vH'!tz$<!tx'7S6=!t{B!s=;!x2W6<Q62Q!wo0>!woI!w_-Q!wZ&<!wJ'4O2S6?O3S6@Q5JO3S6A!wPK!tCB8!t}0!yiJJ!s[0S6BO8S6CO8O8O8Q5NQ5QpB212!#A%$!#A;$7!#D#$i2L4__x!$$J$Li2M4__x3!s4$Mi2N4__x!%^e$Ni2O4__x5!s4$OQ!#5t14ag01iIS6D!#7q$S6E!#8I$f3!#;>'f5O2f!#;,-!#6|'!#>o$f!#@8&S6FQ5UQ!sr,G!sr&5!#A''f6O2S6Hf3O2S6I!sx,!sM$4!#Ao$6JQ6J!si'K!#F<'!s+/128!s+$L!s+$M!s+$N!s+$Of0f4f;!#9q%XO1f3f:f9f1f@f~O!#Ck$!s+%H!#Dw&P2r!#DM$Pi2Q2q!s2%!w@%!#E[%!s+$C!sV%!s+$Ei2R1r!s1$Ri2S1q!s1$S!s+$F!s+$!#ES%!t8-K!#<B2!#Di'!$Wk$?!#fJ&@p!#Bo$f0!v}%!#eq$!s<'Q38O2!w4%LQ!#bQ+4RQ4SQ4VQ4YQ4[Q!#^P'!#Z2'!#^P-M!#]P4A!#@E-!#^E:N!u$'!#^E-N!#_E,!#3:$M!#E^2P!#BT&6N!t%;O!tv2!s;'!tv/5_!sd3_!#Ap3!#CE0QO!#Yp1!#AV/O2!sy$!#CE4Q!#CE6!uD+!#ZC'6O!#CW$6O!vT0!#CW+!#B/+!#CW,5`!#CE%`!#CE9S!#CE<!#B%'6P!#CH7T!#CH<!#Yg&S6Q!s8,!#YL2!sP2ReQ6R!w+,V!#He'!#LD0WO!#LD6W!#LD5!s:'S6S!w>7!sE'Q!#L<7X!sc+T!w>&T!t/&!w>3!sP'Q!#L17Y!sn+U!wP%6U!wP:Y!#L1<Z!sk+V!wP8Z!#L1<[!sa+W!s8,!wP8!sP,XeQ6X!#bH+\!{V5!s>$]O!#bH6]!{V,!~I+!s:'S6Y!#bH6]!{h;!sD$^!sc+Z!wP&Z!{h5!sP0!#bE8_!sn+[!wP&[!#bE9_!{z8!sA$`!sk+\!#bH7`!{z8!sA$a!sa+]!s8,!wP3!sP2^eQ6^Q!#as7b!sK+_!v5&_!v5&S6`f;Q5cO1S6a!{A6c!xW+b!s`&b!{A&S6cfBQ4{O1S6d!s`6d!tB+e!s`&e!tB&f3!#bU%J!#bU$!#bP$S6fQ52fKQ53O1S6gQ4Up-0!s%8!#>j21!#Mo5Q!#K>+!#K;$XO2S6h!s:1VO2S6i!s:'!#LK'k!s/'oQ5tO3S6jO3S6k!#M/&vO2S6l!t5&!s/5!tG3YO2S6m!s:&!tP+!tE6!sU%SO2S6nQ6j!t=%!tA-o!t8'o!t8:ZO2S6!su'!tA+!sC&WO2S6q!tL,!uF'!t,+r!t,'r!t,3!sz5!u=,q!uF4l!u20!t,+s!t,'!s//!#OR&!s$5!#Oa&Q!#O\/!#O<,8O2S6tf4!#O<,6uf2!sJ'!s;%f6!sT&9O2S6vO4!#P'-|f3!s~6:O2S6wf:!s~,f7!s2,O4O4!#PDXQ!#O6J67!#JE31!#OK,c!&OB$6xO1S6yO2S6z!#O1+dO2S6{!#O+LQ!#O#V!#ha%MO2S6|Q5H!tK&4@O2S6}!#JR'~g01ifS7!#Mz7f<O6S71!#KW-!tom6?Q5HQ68!#Lb&!tQ:=O6S72!tQE!v'AM!ux,12Q4@O1S73O2S74!#N13!t,W!xu$!t,&5O2S75!wF'GO2S76O3!ub$7!w='7!t>g6}!t3&34O2S78!t3%75!t3+9!uKgJQ5M!u5&}!vJm6!v?+CO2!t,%!#r75!s%Gc!s%Q!$M<-!s$YS7:O2S7;!v'Ig01jJS7<!|El!xa&bO2S7=!#ZB07>!x@J74!w9V!$4b>S7?O2S7@!#[4'!uQX7;!uF2A!~s;>O6S7B!t7$!#Ym_{!#Y807C!sua?!su$7!y03!#]W9!y'Q!v$:?O6S7D!#\LD;!xl'!~4+BO3S7EQ5F!#:#+7!tbi@O6S7F!tbNJ!zH93=O1S7G!y{,HO2O3S7I!wv+J!u%kAO6!t~e12Q73O1S7KO1S7LO1S7MO1S7!%#/$7OO2S7PO3S7Q!u7+R!u7kB!u7O!#6|'1HQ7GO1S7SO2S7T!xx/!tMQC!tM\!vE$UO2S7V!tM-!s$+6!#cU$!s$3!#ce@!#c]$!#cU$!#cM$!#cE$i2T4__x6!s4$Ti2U4__x!sZ%Ui2V4__x!sb%Vi2W4__x9!s4$Wi2X5__x10!s5$Xi2Y4__p!$%{$Yi2Z4__p!#M7$Zi2[4__p!#dz$[i2\4__p!#dz$\i2]4__p!#dz$]i2^4__p!t[%^i2_4__p!t[%_i2`4__p!t[%`!#MxY!#eb'5!#eb+:O2f6!#eb34Mf7O2S7Wf;!$IJ&f5f3O2f=!$+;';!s0%1Ff;Q4GO2f8!s7-34O2f<!s7+6Q4E!s709!$YC$7:O2g01jnS7X!tI&3b!so-8f@O2Q7?O!$Jy+7:f8O2fD!s9%!uE$>!#cx%!s3$=f>O3Q!su$fHQ4=!'+r%Ff;Q5AO2Q5EO!$N-$!sI%I!sI'f;Q7H!sA0J!sA/!}b$Y!sD-K!sD+=Q7S!s_&1lfL!s>/UO2!s$/!#iA'!s+h!#i'=!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!$8:$[!s+$\!s+$]!s+$^!s+$_!s+$`!$^N32!$fb$7ZQ1HQ1fO1S7[O2fP!w~'Q7!#Z^$!s8-!s^+Q1g!s?;K!s?:5A!s?:3Sfw!#gT$!$WW,4=fP!#iX+!$fe&S7\O2Q4Q!#[-+i!#X8&7]!so&!$Rn%!sY$!$M?'!#Z+'!sV,^!s8/!t4+7ZfP!tj,f<fNfOfRfYf]fafifqp!$pP%2cOMpB!$50$a9__sat113!$35$ai2b!s9+!$3<$b!s+$<!#lm,>i2c3H1!sX%cQ4`Q!|K+!v<+b!vU&S7_fI!v3%I!w_$_!{g2!s\4!wL$!sY/!sA,!|-1!s`5g!s`=O!s`7h!sH,O1S7`!yJ%!t}0`!|j/!ys'`Q!z,$!sO3!|{2O1ei2d3H1!$8P$di2e3H1!#8e$ei2f3H1!#8x$fi2g3H1!$7c$g!vt%i2h3H1!wH%!$9P$?!s+$@!s+$A!s+$!#r';!s+$!#qm5i2i!xK'!#s:%ii2j!x^+!#s/$ji2k!s9+!$:>$k!s+$!xw%a!s+$KQ4`Q1Bp+02Jf1O2O1S7aepB012!#9_$4Q1?Q6LQ7a!#35,!s;$!x&5!$P[&!#r~0!sA,K!xd<J!y'&!s`;g!x%3!s]-O!s]<5A!x3,S7bg01kHS7cQ1?Q1FQ5[g01kfS7dO2S7eQ1?!{h9L!{h+ff2!t6%2!y@$f!{h?L!{h'!sY/!sA,!{h>L!{h'!s`:!{h6!$3g%S7g!s[/f0!{Z5f0!{Y%!sM2!{X4i2l1z!xo$lQ!$U-/!#pu6!$Tk$!#pu%5]O2Q5\!#pT6L!#pT65^!#gE$5^!#pB9M!#pB?!#xH&S7h!#7~$7h!#pB9N!#pB<O!sA'!#p?6O!s^46N!sA&P!$8y6!#yJ&Q!#pi-Q!s;,f5!#k6$7iQ1lQ!$8o&!#js%7j!#|%/!#Bo<!#ex1!#eT%g01m9S7k!s1&bS7lQ!$/X&7mQ!$86,6n!s/&!sS$Q!sN%1HQ4@O!sS$n!$7A$7o!sM1nQ5mO3!s4'!$7U$!#fi27p!tm&!s/+!#hw+!$8F&6iO3S7q!t'1mQ5p!$:#+!sQ+nO3S7r!sQ'o!sT-tO3S7s!tL2t!tC'!$9w&!t5+!#k1'7rQ!s]'!tj-t!vk,6n!sw+O2S7u!uG3!s/,!sA+t!s8=!s\/!#ih<O!#il;zf2Q5|!#i1$5Q1?f3O2O!#hU[>!$1zN!$3t165O3Q!#h/O!#]6n?!tf'1O3S7v!#fc/S7w!#SmVK!#UN$x!#P,'S7y!u&o7I!tt2z!ttWg!tt%{!tt-|!t]YQ!t]2}!t]G7E!#SD,S7~!#^ZD!#^,D!#WAg7!#UrB!yI,?!#i:%!#b#D!#aR<8O6!#aOc5G!wH$?!#`Xw!xjAE!#o|G9O6S80!#\'S!tIAx!tI2J!t-r{!t-2R!t-q!#cg-!#\Q-!#iM@!s%2!$toDS81!~G$82Q61!#p$%!uJ+!#3=K82Q!#_VG!uhF8!$J{&7[!#pZ&!t_Z!#_hB!#_\X!#^e$!#^]$!#^U$!#Ag;!$C9'!#F%+f3O2f5!#F#,!#Gx-!#TQ%83f2O2S84!#GT'!#L6+S85!sY27HO2S86!sY%7!sY/!#L/%S88!sV0OO2S89!sV%:!sV-!#L$+S8;!#]5'6!#]5$!#[}$8!sl&3f6!#]p53O2f9!s9$30Q5Rf7!#JO15!#XZ$6!#_2%!sA11K!sA%Q4=f6!s9%!#Kv6f5!#Kn$!sP2!uJ$<!sS3Q1Ff7Q81O2S8=!#P4$!s^-Q8=!#TN58=!#Ks$!sO3!#^K[!#^#B!#]a/f0Q4=!'PA%!#N?&UO1!#a3-!#Nv/U!#\6$c!#\633!%9#,UO1O2f3!sO&!$IG,UO1f9f:f=f]f^O!#U>$9!#U\,!$H9$R!s+$!$H]B!#Q}7K!u1&S8>!$LM+1FQ8>!#Q}'S8?!s_:!y$$!s\/!sA,!y0'S8@!sc;g!sc=!#R'%S8A!yC2Q5[!yD&B!yD%!u&0B!yD7B!yD%!sO3!#Zl4!v?&!ud%!u,%!tN27e!tC57e!#\16e!tC57e!tC8!#]<'!%vR$8Cg01nKS8D!s=/O6!#Z/+K!#Z/%8E!#Z/37bQ8E!#Z/-g0203S8FQ1!'3,/p+02!#_$$@!wT+nO2S8G!'WCA!s_7pO2S8H!'Ct/S8I!sbIrO2S8J!sb2K!sbIsO2S8!'<d0S8M!sb?!z9,uO2S8N!'5s/S8O!sb$!sY'!'AH$!wc'JO!'/|/S8P!sS${!sS0@!sP&!vk&QQ1}O4S8R!sQ$~!sQ+!s?+S!sj@!vv$TQ21O4S8U!sj3!s?'V!sj@!v~$W!sQ&X!sj3!s?'Y!sj@!w-$ZQ1iO4S8[!sg0!s<'\O2S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2!wr6JQ!zE0!sH8!tp+L!w4+h!zy0p+02;!s[0L!s[,M!s[+i!s[$g020NS8j!t63M!sY,O!sY+k!t6-f1g020hS8lp,!+/=&p+02N!}a&NO1!sn$!tN2N!ss+mQ!'|A-1O!'el,p+02GQ1!$Xt&8k!#cT/8kg022NS8ng022nS8o!sp02!sp/O1O!%a4%g024<S8p!t|1P!t|&PO1f1!#\V/g025^S8q!#5/+!u7%QO1Q1HQ7MO1S8!yz$s!#@;$t!#@;&Q8sQ8nQ1`O1S8!||$vO2S8w!#3[$!sN11}!tl%S8xg026ES8yQ8tQ8w!sN3?f0i2m1x!wC$mQ1}O1S8zO2S8{!uR$6nS8|Q8tO1g027LS8}!#Cl%4=!sc$!s^&!s4$Q1?Q8|Q4=f1f0!#ca$n1y!sH$n!sN%S8~f2f2Q4xQ1?!uU$90Q8vQ8{g0281S91!#D{21!'^W$!t8,!s1:F!te'xQ1?g028W!s7%g029:Q1F!ta&4O2i2o1m!s]$oi2p1!th%pS92!v~$s!sh%Q8sO2Q8uQ8zg029^S93g02:CS94!tg,8n!wV$!t_894!so'nf0O!$MQ&mS95Q1`Q1}!sD&!wn$<OBO<O6f1O4S96Q8x!$_m8!$ZW'97Q!$_p-T!$]x04v!$]x0S98!$^a+U!#fB&99Q!$^d-UO!s;$:Q!$__'6S!sm3;!sm,!%5K'9<!sm0V!tY'5!#D>/S9=!#iQ+!%55'9>!$_Q2XO!$_Q6!%52'9?O2Q4~!#Je+S9@!#ii+!sM,A!$_Z8Y!sG+B!#i~$9!#@~$!u^'S9C!#j%+!sS,D!$|98Z!sG+E!#EO$9E!#j+/S9F!#j/+!sS,G!$_x5[!sD+H!#j5,S9I!#j8+!sI,J!$_~5!$Zi&S9K!s8,!sn,L!$[W/!sS,MeS9NQ9M!wb,]!y5+O!#n82^O!$`/6^!sW+P!$`2-!s=,Q!wt/R!wt,!sH,S!$`88_!sG+!$`8%9!$`80S9U!wt,!sS,V!#nz8`!sG+W!wt&W!wt2X!wt,!sS,Y!#o$5a!sD+Z!wt0[!wt,!sI,\!$`J5b!sD+]!s8,!sn,^!wt0!sS,_eS9`Q9_!$`P+c!x8+a!$`S2dO!$`S6!$[/'9b!$`V-!s=,c!wt/d!$`Y+!sH,e!$`\8e!sG+fO2S9g!ww$f!|m&S9h!sz'i!$`e+!sY,j!$`h8f!sG+k!wz&k!wz2l!$`k+!sS,m!$`n5g!sD+n!wz0o!$`q+!sI,p!$`t5h!sD+q!s8,!sn,r!$`w/!sS,seS9tQ9s!$`z/7!#w,%7^!v>+uQ!$`a7j!xk+v!{j&v!{j&S9wQ!$`Z7k!tJ+x!sY&x!t4+y!$`]$6fQ52Q!$`E0Q!#<e5!s%+!#uW1mQ6j!#ra&9z!sE4!$^u7u!#s>-9{!s[&!s/,z!#qe2S9|!#qX=!s7-6vf9!$\G,9}f6!$[J-!$\266t!$[n-S9~O4O4S:0!$[t~!#rE8!$[t'2Q6xO1S:1O2O3Q6?!#rU,S:2!#i}B!#bU\!#e9'8rO2S:3O3S:4!#b[Y:4!#f,&}O2S:5!#dG-!u7v!$]g$!$N#+!#k'9;O6S:6O7S:!$P5a}Q5Hg02:b!v\$!$T/$:O2Q11Q3>O1O3S:8!#n%2!$Yi`!t2%8O2S:9O3S::Q!$Ywr{Q76O3S:!$Sz0!t$g7Q!$\z&6!#vJ&S:<!#za~!#za1!$Xf%!%5^$<O2S:=!y@+1!$WB_!so-2O7O7S:>!$V0f!$W#':?!sua!%4&$!x;4!#3'WJ!#zc0:@!~mG!{n+O7!$Nq2S:A!#nBaT!s+$U!s+$V!s+$W!s+$!#nZH!s%/!$M1'!#Aa+f9O2f4O2S:B!#=s':C!#TY'f3!#5~%D!$8@/:D!#Sv'!sQ&4Mf6O2!$ME%f9!%oW$!si%4!~0&Ef:!s:+:!$gI$:Ff5!s:-34!si%S:G!#d`+3bf>O2fA!#n@->O2fB!tL%!uF$;Q2~O3S:H!s6'f!&=Z&0f:!tc$4=f;!%qt%!u\%!s+MS:I!s;2!$KZZ!#lq2!#iC,30!#lP$~O1O2S:J!#lS2:JQ7?O!$IR/!sY$1iO2S:K!sk/9!s0+6!s0+!$I_3!sc-L!#Z-$30O1fQ!sD,!$IR%[f\f`fdfxp+01k!#C&$FS:M!#m[,!$C4$!$I95!s+$c!yc'Ap!$JS%J!wV%J!wV&S:Ne!sP$d!s+$!s2%!%Z8$!$E~%!s+$!$Ewk!s+$i!s+$j!s+$!$EP/i2q3Ha!$E|$!%9W$K!u70PO1!#kW+3@O2S:OO2S:Pef7!#^71Q!#X%497Q98Q99Q9;Q9<Q9=Q9>Q9@Q9AQ9CQ9DQ9FQ9GQ9IQ9JQ9LQ!#Qd$9OQ9RQ9SQ9UQ9VQ9XQ9YQ9[Q9\Q9^Q!#M:$9aQ9dQ9eQ9iQ9jQ9lQ9mQ9oQ9pQ9rQ!#Hb'!#HG$!#Gr$!#GE5!#32&!#Eq$!#Ef25!#]Z%f1!#D{,:Q!#DtB!$6N_!#C$$R!#C$ZRQ:5O3S:S!#Bx4!te:!#8@I:!sw+S:T!#8-HS:!v~+!#6]&0!#6]%V!#rC/:V!#6]1f1!$G;/!%?u,:W!#4D4S:Xf0fQ!~5-NO3S:Y!t`$!}iP@!}i47\!tE%Z!}i~!}iS!s+$!}b2@!}b4!#hF'P!%CU-:[eO2O!wm%!#uZ%f0O;O4i2r1X!s7$r!s+$0!#d~$n201100001012112m000Q8FQ8IQ8g!#nF8!#u+-!#nFEpO2S:\!#t|/p+027!#nF?!s[$]!s[$Q!#nAD!sT$^!t1-f1Q!#n<V!sn$_!#mJ,W!#n<0S:`p!#n?0:^!#n?/:^Q8nQ!#n5/W!#n54S:a!{s&!#n3LQ!#n-;!$5M+cQ73!$57,:bO2S:cf!y,$d!#@z+cQ8nQ1WO1S:eO2S:fO2S:g!}Q%!sN1!#WP$O2S:hQ8yQ:dQ:g!sI2!#jO,2!tC$iO2S:jO2Q8|Q:dO1Q!#n-<!#ma%90Q:fQ:jQ!#mR^92Q:cQ:c!#k\%:cO2Q:eQ:iQ93Q!#laK5Q1WQ21!sk&!uu$<S:k!#lL,:lQ:h!#;I~!#;Is!#GpG!#ZJ,!#Y<D!#Wu~!#Wu'!z|%mO3S:n!#;sZnQ6<!#Wj6!#L1~!#L1Q!#Kb0!uk%o!#Kb0o!}>+Q!#I0xQ!#F|O!#F\~!#F\S!s+$!#;q&!#F27!}g~!}gz!y3'!#F21!#En~5JQ!|y%p!|y[p!|y$S:q!||6!#D}Kr!uq'!#D}+!{x%s!#D}0s!{x-!#D^7tQ!#DLO!#D+~!#D+`!#CU;!s2$!#CP20!#CP7KQ8f!#CP8J!#CPPrO2S:u!#CP33!#CP?!s[$v!#CPJ!sT$w!#CPd!sn$xQ!#C64w!#C60wQ!#Bj{12Q3<O1S:y!#Br-zO2S:{!#Br$|!#82+{Q!#Bj$}O2S:~!#Bj%!sF0!#Bj';0Q8yQ:|Q:~!sI2:iO2S;1!#BZ%|!#BZJ}Q;1!#BZc{Q:{!#BZ&{!#BZ'!#Aq/;2Q;0!#Aq~!#Aq~!#Aq~!#AqszO2S;3O3S;!#rhZ;4!#Aq~!#Aqw!uk$5!#Aq/;5!#Aq~!#Aq~!#Aq~!#AqK!}g~!}gz!y3'!#Aq~!#Aq4!|y%6!|y[6!#Aq$;7!#Aq];8!uq'!#Aq,!{x$9!#Aq/;9!#AqA;:!#Aq~!#Aq~!#AqvMQ8e!#Aq8!$S%-!#AqEsO2S;;!$S]/p+01o!#Aq?!s[$<!s[$!#AqE!sT$=!t1-!#AqY!sn$>!#]X,]f1O2S;?!#^F,;@!#B61;=!#B6/;=!#^F3]f2O2S;A!sl/!'i/,!#B]p!&eO+S;CO2S;D!tL%E!#8i+DQ8nQ1]O1S;FO2S;GO2S;H!#BX$!sN1!$6;$O2S;IQ8yQ;EQ;H!sI3!#AF,iO1S;JO2S;K!#Bh$;E!#BhI;GQ;K!#Bhb;DQ;D!#Bh%;DO2Q;FQ;J!#^DR]Q1i!$Kg&iO2S;LO<S;M!#CT-NQ;I!#CT~!#CT~!#CT~!#CTr!{#%OO3S;P!#9YZPQ61!#CT~!#CTs!uk%Q!#CT0Q!}A+!#CT~!#CT~!#CT~!#CTC!}g~!}gy!y3'!#CT~!#CT5!|y$!#}7Z;R!%5H$;S!#CT^T!uq'!#CT+!{x%U!#CT0U!{x-!#CT7V!#CT~!#CT~!#CT`!#zq8OQ8d!#CT8!$ns-!#CT;G!#CT'!+~A2p+01k!#CQ5G!#CQ'!sX'g02;E!#CG/G!#BW'iO2S;W!#AV&Q1wf1!s3,LQ94Q1v!s/'a!s/']!s/'^!s8-bQ9!%@F/S;Xf0Q4xQ94g02<XQ;XO1O2O:!#D|-;Wg02=aS;YQ1M!tG+!s4$g02>>Q;X!#{T0O3!uF$?KS;ZQ1:Q1vf2O3Q1=Q!s6&]g02?jS;[!s4$aQ!s/&vf!%Aw'!sQ,!sC'^!s/'!s8+!s^-4!%B[-=g02@HS;\!u;,Q!vp,!&AU';]!#E[,v!#|{0S;^O4S;_!sh2;]!#F<%;!'Nb%!sh-a!u$'!te-5O3S;`O3!sO+;?!sX-^!sX'!uQ8`!uG&2Q1t!ws'aO4S;bQ!uP1;]!wR%Q;^Q;a!,n1$!$vW,R!uq,!&^d';c!uq03!uq1dO4S;e!sh2;c!uq'd!uqH6O3S;f!uq/A!uqLf!uq+;@!uq'gO4S;hO2S;i!#4}$Q1lQ;_Q;bO2!ty/;c!v+'dQ;gO3O4S;j!sX%g02@cS;k!vX0!vR$5f3O4O3Q;_g02B<S;lQ;eQ;hQ;\Q;j!vm0S!vm,!$k;';!$s^-vf4!vm1nO4!se2;m!vj'n!vj%S;o!vmB7O3S;pO3O2S;q!#MS/!s9$r!vzLp!vz,B!vx%sO3S;tO4!%Sr';i!t~/;m!vo'nQ;tO3O4!sM'k!w;0!w5$5f4!vg%hQ;!vS0!uW+;q!v:/uO4S;v!v=3o!v='!+]^&;sO4S;w!{_0!sz$!th&uQ;s!{_4T!wp$!%26-1iO2!#Q53v!,wW1!wW&x!wWB8O3S;yO!|I2z!xZ/!tO$;x!uC'!+LB%S;{!x-04O2S;|!x-Ly!~u,!vn%r!#6v-S;}O3S;~!x<-1lQ;vQ;w!|5/TQ;x!vZ'zQ;~!xD7!v~%!vx$5f0!xD%!wH1TQ!uA+;|!u|-<0O4S<1!v#3{!v#&<0!xD'}O4S<2!sz5!th%<0Q;}!xD4U!xD'!xG'V!xG=6!xG5!sL4!xJ79O3S<3!xJ1!x'&<4!x'0!yQ0S<5O4S<6!t{2<4!uo'5!#683!xZ@<!#:r&2Q<0O3S<7O4S<8O2S<9!xK,<1Q<2!xK/UQ<4!va'5Q<7O3O4S<:!xN3!w0$!w&%!xN'<1Q;lQ<6Q<8Q;\Q<:!w@0V!w@3W!w@=7!w@Z:O3S<;!w@9<!w@0!xJ0S<=!}//!tx$<<!w='=!sh'>!w@L;!w@'S<?Q<5O3S<@!|b-<9!t;/<<!w5'=Q<@!|Z7!wY$!wS%5f1!w2%8!#5x/VQ!tl+<!#_6-<AO4S<B!uR3>!uR'A!v{&!z9%C!|Z0!sz$!th&A!u<$!|Z2W!x@-!xC'!${q'<D!xF68!xFZ;O3S<E!xF9F!sh4]!yV7S<G!x,LE!#5{+!vh,H!y9/!uq$<G!ve'H!ve'=!#680<BQ<C!|k/WQ<G!vr'HQ<=!x\7!w>$!w8%!|h+C!&d:E!$}_'<IQ!%'K-!'p$$!%'K'6Y!%&\1<J!%&\+\!$ru&<KQ!%&\-\!sj$!%'H'9QO2S<L!sm1M!sm,!&Yu'<N!sm0]!tY1!$}$/!sV%O!tk3P!%#%+!&Z6'<Q!%'e2!sg$!%'e3!s},RO2Q<O!$yy,<S!$~o+!sM,T!%'e8!&Yz'<UO2Q4=Q<!#R~&!st'V!$~o+!sS,W!%'e8!&Yc'<X!$\a$<X!$ys0<Y!$~o+!sS,Z!%'e5!&Z1&!$yp-<!$~l,!&ZQ'<\!%'b5!$}{'<]!s8,!sn,!$~l0!sS,_eS<`Q<_!w_,d!yL+a!%'b2eO!%'b6e!sW+b!%'b-!s=,!$~l-<d!wq,!sH,e!%'b8f!sG+fO2S<g!wt$f!$zy&<!$~l&<i!ww,!sY,j!%'h8g!sG+!$~l%<!$~l1<l!ww,!sS,m!%'h5h!sD&!ww0n!ww,!sF'S<o!%'e5i!sD+p!s8,!sn,q!ww0!sS,reS<sQ<r!%'e+j!x;+t!%'e2kO!%'e6!$~:'<u!%'e-!s=,v!ww/w!%'e+!sH,x!%'e8l!sG+y!|j&y!|j&S<z!sw'{!%'b+!sV,|!%'b8m!sG+}!wt&}!wt2~!%'b+!sS+=0!%'b5n!|m6=1!%'_+!sF'S=!&eU6o!sD+3!s8,!sn,4!%'_/!sS,5eS=6Q=5!%'_/:L!v;%:L!v;'=7!%'_731!xe'=!'2[$Q=!'2\'=9!%'_732!tJ+:!sY&:!t4+;!#dk8!$c=26!#dh+!#cW>7I!%$6+!s+%7v!&BJ,NO1S=<O2S==O3S=>!$br$=!%jE+!#ci>S=!sn%!{2%Ff0!%_o$=A!#@-%7gQ!t&%B!$aA$=C!wR$!s`$Df0!v&&7O1O1S=!#b8$!$`QI!t@&!sh&0!%X]%S=!#AS2!$ly+=G!tZ&H!tZ$O3!#dL~!#dLVK!uL22X!uL&Q<FO3S=IeQ=IQ!&/l'!#D0-!%@,'=J!#D059!#D0Y<O!#Mg7!tN$!#B;&Yf0!#D4/!t:0S=K!#e-%l!'+'$!t|,!wt%Lf0O!#N:,XQ=L!st0!#F:04!#BoE!#A<'=M!#Bo/!#A<16[!#A&1=N!#B$+!%?s'=O!#B$/^!#Bo1W!sj3P!sj,!#@n'=Q!sj0_!tV1<X!sj3!&{c,!#@d'=S!#BZ2aO!#BZ6!#@G&O2!t#$!#5N+T!#=d+!#@k'=U!#BW8!#@N'=V!#4H%V!s{&!st'W!#=^+!sS,X!#8h/<]!#8V%]!#8V0=!#BE,!#@l'=!#BE6!%?J&!#8V/!#BE,!%?j'=!#BE6!%?4&!s5,!sk,]!#=I/!%?^'=^eS=_Q=^!wG,!#@4'=`!#BB2gO!#BB6!#?o&O2Q<k!wG/a!wG,!#@;'=b!#B,8!#?v'=c!wG&!$eS&S=d!sw'e!wJ,!sV,f!#B&/<p!wJ&p!wJ2g!wJ,!#@?'=h!#Ap5j!#Ap5=i!wJ,!%?w'=j!#Ap5k!sd'!s5+!sk,k!wJ0!sP'S=leS=mQ=l!#Am+!#?b'=n!#Am2mO!#Am6!#?E+oO2Q<}!wM/p!#A[+!sM,q!#A[8!#?O+r!wM&r!{n&S=s!sw't!#A[+!sV,u!{q0=3!wM%=3!wM2v!#AI+!#?p+w!{3,:K!w>0x!#A:'!#:r,y!#A:431!{b+!s5'!sk,z!#A7-!sP+S={eS=|Q={!'#l7!#@;,!'ba%=!'ba&S=~!#AI83!xA'>!$8Y$Q>!&;p'>1!#AI84!t4'>!$+W$Q>2!t4'>3!#AIpQ!#AI2=?!#~$$>4!&#J/3`O1O1S>5O2S>6!$0C'!#AKA>7Q!#AK1OO2S>8!#=I%=C!u]&9Q>!%{K&!s]$:!#AH'9O1O!&Io$!#AEW2!%r?%S>;Q!#[u/!sG/!tR%<!#AK$>=Q8rO!w6%!td&!#AU~!#AUgZ!u\+>!u\8!%Y]+>?!#AL5:!#ALY=O3S>@!#AO7!se%=K!st:!#^??>@!#^?4!sn%O3S>AeQ>A!#D&3!ub-!#\w'>B!ub6;!ubZ>O3S>C!ub>!#C3-!vo0S>D!u|XC!u|;Q!#EL-[f0Q>D!#E26[!y'+E!#E20ZQ>EQ=KO4!$G-3\!$E3%\!$G-$[!sT%!sx+!%^_'>F!vr0<!ue1!sR$!#4D$!$Ee'!s:$!#Eh'>H!$G=/>H!wo6=!xm6!%ml$BWS>!%xA$!t,%Ap!#Eh$f1O2Q:OO2!%z]+^!%z]%>J!&+8%mQ3CQ3!$<B$AQ3Cf0!+p|$2_O1!%>I&g02C1S>Kf0O!%0^/Q!s9%g02DJ!%i1$!#78$LO!%i:$1O2S>M!t5'LQ3L!t5'!+ZX'!t5,!u2%3N!t34!s9%Q3O!t1%S>N!t4%O!uL,_f2O2!tN%!tG%S>PO2S>Q!%AD$g02Ecg02G@!xL,!%~]&`g02H_f1!#hd%>RQ!+Sf-!&#e+A!t{&!wn,3@O2S>SO2!uT>`!xo%T!uT1!tG$=f1Q!uA'U!vO,O2Q1l!uP/0O2O1!#56$f2Q1h!+T4$S>VO2O2i2s2a'!sb$s!sq%WO2S>XO2Q>IQ>MQ>Xg02J6S>YQ>QQ>WQ8jQ3LQ>P!+S&%lO!+S&%2!+Xm%l!t+%ZQ8F!+T5%>Z!uC&^!wq3Q>ZO1S>[!$9b/>[Q3O!s@$!x}%Q>JO2S>\fhQ8F!vl'G!z`/!&,X0!tV-!sf'!$O<=Gp!#Mg->!$PK$>^!z`,]Q8nQ1vO1S>_O2S>`O2S>a!w+%!sN1=<!z~'bQ8yQ>^Q>a!sI2!$Lk,=<O1S>cO2S>d!$N}$>^!$N}I>`Q>d!$N}b>]Q>]!$N8%>]O2Q>_Q>c!$N}RvQ=<!sk&!#>&$e!%si/>fQ>b!#SS8!#OD'>gQ!#SS-b!#Q{09!v@$!#fe%!#E@%>i!#Rj+c!#D:'jQ!#Rj-!%I6$!#SV'<c!#Rj1>k!sj,!#OU'>l!sj0d!~0%m!#oG5!%g&'>n!t#3o!#OJ+!#Of'>p!#Sk2!sg$!#Sk3!s}'O2Q>n!#J{,>q!#OJ+!tI,r!#Sk8!%h,'>sO2S>tQ4=Q>!+/?&S>u!sz'v!#OM+!sY,w!#oJ8!%h6'>x!#K8$>x!#K80>y!#O_+!sS,z!#T'5!&oO&!#KG->{!#O_+!&oo'>|!#T'5!#i`'>!s8-!sn,~!#Ob/!sS+?0eS?1Q?!'Y:,!#O~'?!&c@3lO!#T-6l!#T-+!t\+!s:,!tQ+?3!wq,!sE'S?4!#T=8m!sG+5!#K]$?!$m_&S?6!sw'7!wn,!sV,8!#oA8n!sG+9!wn%?9!wn1?:!wn,!sS,;!#TO5o!#TO5?<!wn,!sF'S?=!#TO430!sD+>!s8,!sn,?!wn/!sS-@eS?AQ?@!#TR'!#PV+?B!#TR1!#K0$!#TR2!#KF'O2Q=!#TO-?C!#TO'!#Kj+?D!#TO733!sG+E!w_&E!s{&!st'F!#TL'!sS-G!#o%7!#Q4+?H!w\&H!w\2I!#T^'!sS-J!#o%435!sD+!#Tp/?L!#Tp+!sI,M!#Tp56!sD+N!s8,!sn,O!#Ts/!sS,PeS?QQ?P!#Ts87!sN+R!vM&R!vM&S?S!#Ts88!xb+!%|c%?!%|c&S?U!#Ts89!t4+!#at%?!#at&S?W!$_lV!&jM8Q5kQ5tO!%sJ'?X!sP&?XQ!%sA,S?Y!'P]C7O2S?Zf8!%rl+8!%To,?[O4!&fC,!%s{&3!sc&6O2S?\O4O4S?]!'P,~!'P,@5DO2O3S?^!&fa0S?_!$brY!&ejH=>!%U>+?`!t9Z6~!%qb::O6S?aO!%n?aMQ5HQ6!'L0&!srC!'M\D!'LqD!&dPQ>Q:6!&c[@1!%v3F!&f8,!%Z[_!$^:'6!%wY-!%k|/?b!$gPs!$gJQ!%ks'4!#9T'f8O2S?c!&[^-S?dQ1lQ!&[J+Q83!#G&$?eO!#ND%7W!%k@&4E!%k6&:F!~t%fQ!%k216O2f?O!%k2,6O2f!+]L$:H!s<%f8f9!#L^$9Q1Ff8f:O2O!%jwIS?g!s;2!$i@T!%je>>O1Q3Sp!,GM%2S?h!%jh2?h!%jh4>!#7y%!%jQ%>!%jQ8!sL+!s5,!t9+fQ!tO,!%jX%gfnfrp+0!#@6$9O!#a\$!%_fOG!#:t%!%_f+!u_+7!tL+F!u_%iO2O2!$cU~!$cU]fD!$kd2!#NQ4>gQ>iQ>jQ>kQ>lQ>oQ>pQ>qQ>rQ>vQ>wQ>yQ>zQ>{Q>|Q>~Q!#Go$?2Q?3Q?4Q?7Q?8Q?:Q?;Q?<Q?=Q??Q!#CK$?BQ?CQ?DQ?FQ?GQ?IQ?JQ?LQ?MQ?OQ!#?6'!#>a$!#>4$!#=_8!}S'!$kgS!#90,!#689!&x$<7|!#93:4O6S?j!#4i$!#4XKYS?k!uA-!~D%g!#Wg+=!%vV$7XQ!&gh$88f3!~;0!}f1YS?lf!'G7&!}<07OO2fQ!s}%Q!sA1!&gh&!|C0NO!'9R$!|/I!&`\3!#D',m!|=:1KO2S?n!uV'!sf67HO2S?o!sf;gO2S?p!#6U&!sc4OO2S?q!sc:!'7V-!}\~!}\_O2O4Q>\eO4O!$hH%!yH$!$n=&9O;!#h:/FQ>G!#h:5]!#a%%]!#h:$\p+02[Q!#gR/!w,%!$`l-]!#h:1?sp!$O|$!#h:3^!sf+t!#h:/?t!#kv5!#h:/S?!-<>$?v!wL%Q!#h;4_!#h;7_!#h;%?w!#h;B!,9U$!#g_/?x!#g_2!#du$!#fv-`!#fv3?yO2S?zQ7XQ!#fI@`!#fI%!#f?Aa!uw%{Q!#ez=`!#ez%!#ei$!sK$!#ec$?|O2S?}!vP%?xQ?}Q>YQ?zQ?|!#e^%?y!#e^%mO!#e^&_!#d-$m!tG%~!#e^+?~!#jQ:Q?~O1S@0!#d|/@0Q3O!s@$!w|&?wO2S@1fi!#e^2_!#e^7!tV-!sf'!#e^B`!yy'@2f2O2S@3!#B;'@2Q;FO2S@4O2S@5!v`%!sF1!#Oq$O2S@6Q8yQ@3Q@5!sI2;JO2S@7!#eF$@3!#eFI@4Q@7!#eFb@!s%$!#dY$@2!%5E'!%4Y/@8Q@6!#d]8!$4?'@!&X\'!s>'O2Q4]Q9!#Ce/S@:!#cf0!{y$@;Q>mQ6MQ<!sS2<!sS,!#c:'@=Q!#d;-eO!sh$>Q4]Q>t!se1?!$4E0!se%@!#cy2!$4E+!#cy-!#bY&O2Q>s!#H,,@A!$4E0!s{%B!#ZM/>xO2S@CQ4=Q>!&JZ'@!+B-&@E!$460!sh%F!#cg8!#bT'@G!#F+$@G!#ZA0@H!$4H0!sS%I!#cg5!#bT&!#Z>-@J!$4H0!sd%K!sd,9x!sD&!$49-@L!$493!s_%MeS@NQ@!&X],!#bI'@!&X]3!$49+!#cU-m!#cU+?!#LE-@P!w>,!#bM'@Q!#cF/?!#KL$Q?!%Hs&S@R!se'S!w;,!#b>'@T!#c48!#ay'@!+9Q%@!+9Q0S@V!w;,!sS,W!#c44!#ay'!w;0X!w;+!#bA+@!&Xw,=8!sD&!$46-@Z!#bz/!$MV'@[eS@\Q@[!#bz+!#a}'@]!#bz23O!#bz63!{S,?E!w;/^!#bz+!#b+'@_!{S0?H!w;&H!si&!sb'`!#bh+!#ar'@a!#bh8!#aR'@b!w8&b!w82c!#bh+!sS,d!#bh56!{M7e!#be+!#ar'@f!sd,?R!sD&7!w8/g!#bS/!#D~'@heS@iQ@h!#bS88!sN+j!v8%@j!v8&S@k!#bS89!x;+l!sY&l!{$+m!#bS8:!t4+!+bn%@!+bn&S@o!#bSU!#al,!#`dD!#_J\!'D@M7I!%BS0S@p!tD+!#Z+~!#Z+H!#Y]%!'5N'Q86!wF&O2Q!#Wz~+03?!#UA'N!#;D$q!#Wz2@q!#Wz4?!|#'!#Wz$?!#Wz8!sL+!s5,!t9+!#N]'?!#Wz'hfofsp!-'l%2:!#Wz[8!#Wz78!tL+G!#C5&!#Ww~!#Ww^E!#Ww2!#Ak4@9Q@:Q@;Q@<Q@=Q@?Q@@Q@AQ@BQ@EQ@FQ@HQ@IQ@JQ@KQ@LQ!#<9$@OQ@PQ@QQ@SQ@TQ@VQ@WQ@XQ@YQ@ZQ!#8H$@]Q@^Q@_Q@`Q@aQ@cQ@dQ@eQ@fQ@gQ!#4Z'!#4,$!#3X$!#3';!{I'!#WzS!}U-!#W`9?j!#WzT5!'KM$!#WwN!~#&!uD0!z%$=A!#J-/=A!}h,7Xf3!#X+%4O!#X+=!}L%!#X/4?!#X/<?!#UC,!s]71i!s]<1KO2S@rO!#Xi-?O1fNO!uy%!#XiZ!#:A+s!}+:!'i5<!sE$7HO2!s`;!'i58!s]%OO2S@t!s`:!#X`~!#X`n@1!#X`:3!#X`-[Q?rQ?s!#X`5^!$?[&!#X`$]p!$B0$!#Wx/!vH$uQ!#XF$W!{&,!#Q~/!sL%v!#XF/@vQ!#Ww=`!#Ww7`!#Ww%@!#WwCa!#Ww4@!#Ww3?{Q!#Ww1a!#Ww3@yO2S@!#WwEa!#WwH!,k>$!#Wt=a!#Wt:@{O2S@|!vM%@xQ@|Q>YQ@zQ@{!#Wt%@!#Wt&nO!#Wt&!,ma%nO1O3S@}!#Wt+@}!$@q-Q!#Wt-@}O1S@~!#Wt0~Q3O!s@$!wy&@wO2SA0fj!#Wt2`!#Wt7!tV-!sf'!#WtBa!yO'A1f2O2SA2!#@R'A1!#Wt$A3O2SA!//D%!sF1!#60&SA5Q8yQA2QA4!sI2;JO2SA6!#Wt$A2!#WtIA3QA6!#WtbA1QA!&Dl&A1!#Wt8A7QA5!#Wt8!$;x'A8Q!#Wt-dO!$=S0kO2SA9!#Cj-SA:!#WR0!|%$A;Q@>!$=D,!s^$<!s^1=!s^,!#WK'A>Q!#X2-f!tM'@C!sb1!#X/,!#W2'A!#X/3hO!#X/6!#Vy&O2Q>x!#OZ,A!#X/,!#WE'A!#X/0@G!#K:%G!#K:&A!th&SAD!#So+!#W6'AE!#O]/>!${8%>!${81A!'1f,!#W4'A!'1f6!#Vq&!#OK-AH!#Wr+!#W9'AI!$<[5!$dN&!s5,!sk,J!#X%/!$dx'AKeSALQAK!w8,!#W+'AM!#X%2nO!#X%6n!#X%,9!w8/N!w8,!#WB'AO!#X%/@!%1H%@U!#P#&A!-'[%SAQ!w8,!#W3'AR!#X%/?>!#{2%>!w82S!w8+!#W1+AT!#Wo51!#Wo5AU!#Wo+!#W6'AV!$;}52!sd'!s5+!sk,W!#W~/!sP'SAXeSAYQA!+jN+!#W%+AZ!#W~24O!#W~6!#Vv'A[O2Q?H!w;/\!#X%+!sM,]!{M1!+fE%@b!{M&!sb'^!#X%+!#W3'A_!{J0?N!w8&N!w82`!#Wo+!#W1'Aa!#Wo57!{J7b!#Wo+!#W6'Ac!sd,@j!#W++!s\,d!#Wo/!#D+'AeeSAfQAe!#Wo8!$:6'A!,UN%A!,UN&SAh!#Wo8:!x++i!sY&i!zn+j!#Wo8;!t4+k!sY&k!t4+l!#Wo~!#Wo`}!#WoMQ!$jG$Am!#Wr+An!#Wr~!#WrX!'ej'Q89!wY&oO!#Wu~!#Wu%@!#U<'OO!yR$p!#Wu2Ap!#Wu4@!|,'!#Wu$@!#Wu8!sL+!s5,!t9+!#Mi'@!#Wu'ifpftp+01Ip+02;!#Wu[9!#Wu79!tL+H!#Wu~!#WufF!#Wu2!#Al4A8QA:QA;QA=QA>QA?QA@QAAQABQADQAEQAFQAGQAHQAIQAJQ!#<,$AMQANQAOQAQQARQASQATQAUQAVQAWQ!#8?$AZQA\QA]QA^QA_QA`QAaQAbQAcQAdQ!#4`'!#43$!#3^$!#318!{I'!#WrS!}U-!#Wr=~!$07QAq!#W82>8!$aZ08!#5Q%!#W8&8;!#W1<SAr!#W-4!{V'!#VO5!sA$KO2SAsO!#VO-@!$0:e!#8y+t!{^:!tH%uO!#VR89!#VR<!sc$!#VR99!#L9'v!s`:5AO2SAwO!#VU~!#VUiA0!#VU:2!#VU-\Q@u!#VU$!%Xg-]Q>!%oF&!$p&-?!$-n/Ax!sI4a!sy$!sL1y!sL4]f>!sI1z!sI4^p+02[!sL1{Q?uO3SA|O3SA}O3SA~O3O4SB!zu$!u2+^Q!#R,/!y^$B1!u>0@!t#0B2O4SB3!sh2B1!$1g%B2!$ns%B4!uf9]!st15!uf6!vW1B6!uf9!vW1B7QAzO3SB8O3SB9O3SB:O4SB!}z+!ul0!wx$AxO4SB<!s</!$kc'8oQAx!u@'=QA~O4SB!wN$!um,B!%yW%QB2QB:!%Y\6!t5&QA~O5Q8FQB<QB>f2Q;lQB>!wM2B4QB5!%[E-!vv%!%eo&B!%eo&B9!%[E0!u4-B=QAy!si/!uG$B!&?u&A!/B=&A}O4O2SB?QB;!u%5!sl$QA}!u%%!vQ/`!t,7>`Q8nQ1aO1SB@O2SBA!t-$SBB!%@L<!$DL~!$DLf!#:V6!%0zKxQ62!$Vh+!#:@@!t7$!#M`$Ff0Q1KO2Q=!'<j$128!%0,'>O1O1SB!#AGO!#|I$nQ1FQ?m!$PS$BD!%/L~!%/Li_!#:N%Q>`O3g02JPSBE!sH0`!sH'1!%&@,_!%Hf/a!|O$!#3#-!%&Z&p!%e/&B1Q>_O2SBFf0O!w[%K!}O$B!#5v4BFQ!{B%GQB6!}Z5!%ey&B6!}Z'8!}Z=AQAzO4SBH!}]3A!}]'!/GY&A|!}]%I!#3,/G!~`$!}m6AQAzQA|!#3p%!t,6;FO2SBJ!s~$SBK!}U~!}U~!}U$=@Q=DQ!{vWo!v&$D!%TL$BL!{v~!{vo7HO2QBAO3Q!{q%@!{b?]!#=G0!%3;'2QBG!{Q2K!{Q6G!y>&MQB7!{Q5M!{Q'7!zc'z!{Q=JQA{O4SBN!zJ3!%Tc&A{!sl&?u!{Q%O!{Q0M!|W$!{Q6JQ!#@m$!{Q%!t,91^O1SBPO2SBQ!t-$!#:,~!#:,~!#:,a{Q62Q>4!#:,WgO2Q>9!#:,&!}#Xp!wX$!%b0$SBR!#9w~!#9wngO2QBJ!}#+!#9r0g!#9r?^!zG$!#9r:VQBM!}<-!zR~!zR~Q4UQ>7Q>:!y%Xq!y%$R!%HE~!%HEe@vQBQ!xo97O!xo6B6!#6h'1!#6%%BPO2!xZ,O4QBOeO4O4QBI!s-&?!#Q+$4QB0f3QB!-e_$2JlSBS!t%'!tI,!%]`'BT!#N^/A!#Lw0UO4g02L8SBV!sj+BT!#7^&UO1O1O4!&I^5a!t8,!$P#'BW!&Ia/f0Q!tg+aQBW!tU0C!{Y1!uA%M?SBX!sM0D!t|1YO1g02NKSBZ!t#&b!tV,!#xa&g02OUSB[QBY!u3$!uP+c!sR,!%^@'!%E;4E!th0!uv;e!sr,!#wv'B\!&LY0B1000f0Q!uJ2F!t/1Q!uB+eQB\QB[!sS0G!t\2!uE-f!tQ,h!uE=H!uE5f!#WJ,g!sk,i!#>z&!#>\-H!wn4!xC,h!sb,j!$Y-&B!&Jb-]fI!x-1^!u6/hQB!#SD&B^!w/<j!t3,!#x1'B_!z#<!sU2!uF4K!uF6!we/]fL!u%1`!wh/k!t+,m!#BH'[QB`!w`1l!sM,n!sM'!$c$4M!z#HnQ=G!ymF]fN!ym;nQ=F!ym1]fO!ym=o!u3+31!u3=P!vD1!0$;$4fC!u/+30Q>;QBa!yJ13!$/7+33!#aI&Bb!t%0Q!t%1c!tk-31QBb!yJ'c!vR;3!%RP+!#xC+Bd!yJ;!sU3!tb%e!tb0S!yMDT!u+1f!wH-34!t/,6!t/+g!yP$f!wC035Q?q!w46U!yAG37QAt!yAHV!yA:37QAv!yA3W!yA<38!uN,:!#;0&!u35X!u35p+03!#^\+39!sn,;!#T]'!sh+a!t9$O!#46;3:!se,<!se&SBh!sh3!%vz0Bi!u?/:QBh!ym'i!v~<<!t6,!$~N+!yj:!sR3!uI6;!yjB!sK$!$p&0Bj!wt/=Q@r!y[$j!w]1>QAs!wN4!st$=!y^H@!u2,B!u^7!ym9!t/$>!yp;!sz3K!#68$!se2?!z&=A!sg,C!sg'!uZ8@!z,9!&`O+3B!sq,D!#Hp'!sk+^!sk5!z,1C!se,E!se&SBk!sh3!#BF1l!uB/CQBk!z,'l!wM<E!t6,G!z,C!sR3!uI6C!z,B!sK$!#BN1m!x1/!%j@,H!t2'B[QBm!wo1G!sM,I!sM'!wo3!t:$!#BGG3!+XH+3K!zKM!t/$!#BG:!sz4g!zK3!se$!#BY<3!#ti,L!uZ@!#B\5!',v43!&iy+3N!uZ5Q;YQ1:f!&\d$:!tM%!s9%l!s9,IfkO3SBnO3SBoO3SBpO3SBqg02Pd!t4&K!t4,!-,;'!#t64m!u$/!#qK73J!sI@]fl!sF@!v6$!#DF/!sc0k!vP0!s$&SB!$~p-wQBq!zf1sf]Q7c!&kz$R?SBtg02RVSBu!vW$O2SBvQ!s3$QBpO2SBwO2Q9!&Oa$>Q94f0Q1wO3Q4X!$JM%p!st%QBt!s]%!ul&SBx!sm'oO2SBy!sm1!sU+fnO2SBzf0O2!t#BflO2SB{!s|'!s^$|!s|6z!tY0KO2SB}f0!#|W$!u0DIO2!t<&kO2O2SB~!t-:}!s+$v!t#%!t%68F!sY-v!s+$x!s+${QB~!sZ1!#WR/g02S6SC0!t?;!sp'{O2SC1O2SC2O2SC3O2SC4!sx%!#Ym'8nQBzO1SC5!s4'}O1SC6!s4'vO1SC7!s4'xO1SC8!s1${O1SC9O2SC:O2SC;O2SC<O2SC=Q7OO3Q8}!%an&>Q94O1Q8n!tD%O1Q94!yr%S!$<k&8nf1!sI$!/=h%!y]%1f0O3g02T>!+XP%!#~U$!+Z-&C>QC4QC=Q9!sx&Q!%c/,g02TaSC!%c7&8nQ1Fg02UASC@QBzQC5!$L[%C5O2SCAQC3QC<!sq8Q!sl1QC@QB}QC6!sg'6O2QC2QC;!sdLvQC7!sd'7O2QC1QC:!sdLxQC8!sd'8O2SCBQB{QC9!s:'9O2OB!s$%Q1wQ7O!s?&7OO2SCCO<!$R9%!yT&xQ1^O3SCD!zY$!s?&!t&$Q>5O3SCE!s?$SCFQ8yQ!sM$Q!s:$!xQ@C>!tw&CBQ1^Q>!w5'>!w5$GO<Q8|Q4XO1O6f3O4QCF!td1!|{'LO2SCHQ1aO3SCI!tq28nQCHO1SCJQ8rO3SCK!ty&L!ty$I!ty$K!tyFCHQCJ!v^'JO2Q1aQ8r!s7&8rO2SCM!u%0=O4QCL!u%1zQ1]O3SCN!vg35Q1iO3SCO!tl&P!tl$N!tl$O!vgG!zm$CA!':{%;L!tY0GO4QCP!v\5fpO2SCQ!tc&R!vY6QO1SCS!tk&T!tk&U!tk$R!tk$T!vYGQQCS!vY'SO2!ts9QO4QCU!ts6!vz$VQ1vO3SCW!ts6VO1SCXQ=<O3SCY!ts&Z!ts$W!ts$Y!tsGVQCX!ts'!t1$vQ=<Q>e!ts0[O4QCZg02UdSC[!to&qO2SC\O1!$HL%8nQC!&^&$!sH'p+03QO2SC]!sK0]!sK0ftO2SC^!sH0^!sH1vO2SC_!sH0_!t74SO2SC`!sK0`!$X2$!$Z453!&,j&Q!$Z1,3!/Te$!-F;33!&#a&!$;~,00!-E8+3!-<;&Q!$YW,3!&aq$!-F033!+_s&!ss;\!th2!s;'O!&a353!&`e'Ca!sv3_!t>-!sv$!$Z`03!+a0+!$Z`,!sw+O2QCa!$R9+!$VK'!sG+!%p^73!%xl'C!$RE%C!$RE0!$VT'!sP+!%3i73!$7Z'Cc!v$%Cc!$RQ/!$V`+!-<r4!uB+!#hg&!$RK,!$VZ+a!s^4!tK+!&aP'!s5+!se,!$VT,!%w<'CdeQCd!w8,!%vf&!$Z`13!+`L+!$Z`,3d!$Z`+!tP+!s:,!wG5!sB'!%p473!$a]'C!-=K%Ce!z+0!wG,!sP'!%3u73!&GY'Cf!wG&f!wG:!sP'!$Z~5g!$Z~4!wG,g!s^4!tK+h!$Zx0h!wG:!&GW'CgeQCg!$Zr+i!{Y5!s>$jO!$Zo6j!{Y,!~P+!s:,!wG0!sB0!%ot8!$a\'Ch!wG&h!{h5!sP0!%4+8!#hQ'C!~j&Ci!wG5!sP0!$[55m!{h:!sC1!%o_4!&`K'!s5+!wG3!sM0SCjeQCj!$[88!&G:'C!$Z&%C!$Z&&!$[574!$ai'C!%3~%C!%3~&!$[274!%uK'Cm!sV&m!t-&!$[/<!'K}A!s%&!+dO3!+d92q!+dB6t!#P[+!%oz$Cn!sq3!,YP+mO3SCo!s=4hO3SC!-kq36qO3SC!,ZQ'q!sF3!,ZZ$!tN5!-D=&!s/,nQ!+en1!%qT>!s+%!-Bm%7!%q#%;O2O4!-CB-!+f>'6vf;!+f%8!+f]-w!%r<-f5!s2-3Q!%r#$!%q|~1?Q6}!%q|;3`O2O3Q7!%k>,!-BexJQ62Q=!+\f/!t6w!+\%$61!t6~!t6%7!t6~!t6/8Q62Q:3!t6~!t6%?Q62Q>6!t6~!t6%!-HR,6xO2SCs!tA+B!%vub!{G$!%z<%CO2SCtQ!-EJ'!+hBmCs!+g@'Ct!%x2J!+g=yXO2SCu!va+D!+g=_!so-FO!,\jb75Q!-r&U!x1%J!#4[&8!s/'5!s/'?Q67!#7p'62Q7P!#4f'!s$7!'aQuXi2t5__x1!-5O$t!s+$!$mH0B012\!#<pP!%yT'6!#C='f;O2f7!#Bu,!#Rp&f1Q=<O3!%ey$!s:'4Q1iO3!%e8$!s:'7!s:%>!s:/5Q8rO3!%yI&!s:%!#[&$!$EK$lQ!+f|$=!+ei$Q30Q1Ff!-O%$!-4y,!-N,$!-4W$!%zL,BO2!$0Y$!s7$7:!s7$GO2O!+fX&@Q2~!#bX,f;Q1F!-3?&1Ff>f?O!$bJ%Q7O!up'!s+b!'e2Z!-39$t!$gU$!s+$!-3?/!$q=046!$n\&2EO1O2SCv!$q=2Cv!$q=+X!#F8'4!%S8'!sn-6!s0+!$qJ3!sV-!s5+8n!#Us'1UO2!s8142!s831V!sJ43!sJ4WO2O1f<fSfTfUfVfWfXp+01gp!+g^&?p+031O!/=C$!&a'Q!t7/P!&PX$!s;03l!s;61O!sP7k!u04N!%;2&!y]+!$@0~!$@0Qi2u5cstr!-4w$ui2v!s5$!-1'$vi2w!s5$!&dx$wi2x!s5$!+i5$xi2y4cst!-{y$yi2z3WQ!sA%z!s+/i2{4WST!s@%{i2|4WCC!s4%|O!$ng$KQ4oO4QB|g02VISCw!#o<&fkO3O6QByQ!s:$flQBn!s8%wQ!sL+JQBo!s;%uQ1:!#s?$!sU%mQBp!s@%XQBsO1eQ7cQ1=QBqQ1=!xm$=f!#vz&n!#vg+K!#w5>1b!2U}$Cx!#Ie+O3i2}1lpB012}!t2%fk!t1+!t/Ifl!#9?'!sVI0!tL,!tG&4x!uS%!#xC%:fkQCxO3g02VhSCy!#r|&!$iu$:QBq!sE$Q!s@$!s]$O6!u$&B[!vN$!s-$rO1O3eQ!#r9-1w!/9@$Cz!s4$v!s+$a!s+$]!s+$^!s2&!sL%{O2SC|O2SC}O2SC~O2SD0!#rO-7OQ2!s<$!%NH$<!|c$rQ1FQ1iQ1FQ>5!s2&!sL%2O2SD3O2SD4O2SD5O2SD6O3SD7!#eJCzQD1!#o;J!#nf$CCQ1PQ2~!#f$%!tP%8OBQD0QD6!srL!#fZ%QC~QD5!s\LaQ8rQCMQC}QD4!s\L!#ic%QC|QD3!s\L^Q>5QCGQC{QD2!t:T!vB%D8!#rD&OBO<Q!$Vb3!#Pz$!$VgH!%0=%PQ6!#B;%!&so%=!s/&:3!#Bd&1!s/&>6!s8,6!}S-!$WQAQD7f!#4>$9O4!{K&8o!{g%8o!{g'O9O4i2~3_H!%E;$~i302_HpB0130i313WCC!s3$1!'pF&1!'pF,0!s#$!s_$K!sF?212K!t,%!t#'23WST!s3$2!t#q33WQ5!s3$3!t#q43WQ3!s3$4!t#q53WQ1!s3$5!t#ci361JpB2136i373Q5'!s3$7i383Q3!s3%8i393Q1!s3%9i3:2Q!yN$3:!sj';2Q3!s8$;!t}'213:i3<2R!s>%<!sD%i3=2R2!s2$=i3>2R1!s2$>i3?2Q!s2%?i3@2q!t-%@i3A2q!sh%Ai3B2q!sJ%Bi3C2L!sJ%C!$I~5!'uY,OO!'vW5ei3D2X!xb%Di3E2jl!s2$E!'x8APQ8!+l8$<Q1!'tt'Q1jQ;Z!~w$\g02WFSD9O3O1SD:!sG,1kO1!sO$[!sO$_Q!sJ';O3SD<O3SD=!#H[%!t&&1zQD=O3Q7c!s9+D=!sD,!ua'!$6\$!%Fg&!1{c+SD>f0!uh&}QBE!s~/!sk4KQ!sT/p+01hQD=!&uL0!t7$8C!,j5$D=O4!'[t/KQD>!s<%1!$hx,L!tk0M!tk-?QD:O4SD@!sS2D!&|N&D:O1O1SDAO2QD<O4SDBO!$j'6!tG%:O!$jn,K!so$>Q!sb+O2SDC!t7/D?!tz$!su%g02X`SD!sw2QD<!'Yv$QDCQ1lQD@QDB!uP;N!uP+!s~$f0!sO,N!sO0!1|n,!u&1!1x&$!sP-!1zC,!u>+!w80P!sX3Q!sX1SDE!s[%!vL/Q!s[3R!s[3F!zl'O4SDG!s`2D!'_T'!sJ&!wi$HO2QD;O4SDI!wi8PQDE!s|,!u82DEQ!sg+O2SDJ!tA/DF!u9$!sz&D!sw7QD;!wn'J!wn$GQDI!ug3!ud'S!wn=S!v83T!wG2!u76!'s&'!s]-U!w~3!uS'!%4F/T!sZ0!0[[$DK!|&&L!|W5U!sV0!0Xy$DM!sV&N!yb2!sS$DN!x?&O!|M&P!wb8TQDL!}A&Q!tm2DL!sh&R!sh&SO!'m>/DN!|S-!wc,!sx&!|N$Q8FQDQQDS!%fj3V!%b]%V!%fj$U!s`-p!{u%!%>J&DNf!%fF'DOO!'$Q$Z8SDT!sx1X!sx&XO1!%bu%fO!%bu&!0]2%fO1O3SDUQ<DQ=<f1fb!$m<<<IQ<JQ<KQ<MQ<NQ<PQ<QQ<SQ<TQ<VQ<WQ<YQ<ZQ<[Q<\Q<^Q!'^R$<aQ<dQ<eQ<iQ<jQ<lQ<mQ<nQ<oQ<qQ!'Y}$<tQ<wQ<xQ<{Q<|Q<~Q=0Q=1Q=2Q=4Q!'US'!'U8$!'Tc$!'T6q!,Gc$7v!$thK30f0Q7g!yX$128Q!'S#O!%It'0O1Q=G!%?T~!%?TXKQ!%hW$DUO1SDVQ<DO2e!y0~!y0~!y0+!%ITV!yJAM!+?`1!#g^F=>Q5H!&a=,8O3SDW!#u$,!#g+D!uD&5SQ30Q?eQ1F!,<S$SD!'Qf-!#b%'f0!&ZL+!z5&7O1f`O!#Zv$!zpL=HQ:J!zi~!zi_1F!#4o$O2SDYQ1FQDVQ3O!z}$O2SDZ!z|$_Q<D!$1y1=JQ!$1r-=J!$$s$D[!$,M$!s6&!$,F0!s;&!$1`2>!-[V%D\!$%#$D\!$1Y3!sI&!$1R2>B!s`&!'TE%D]!$,&3!sI&!$1D/>F!$1=6!s<'!$16->H!s:%>H!sP,d!s<+!$,9%!#J<&!$8Y'!sC'!%i='!,qo'D^!%i=2`O!%i=6!,qR'D_O2Q9W!%e',D`!%i@+!sM,a!&~c8!,qY'D!$9v%Db!vz0SDc!%iO+!sS,d!w/09!v|&9!'XC1De!%ma+!,qw'Df!&~N5!$8P&SDg!%e@-Dh!%md+!sI,i!'Sz5!&KM'Dj!s8,!sn,k!t9,!sP,lQ1?Q<cQ1?Q7iQ7jQ5dQ!/tc4!/qJ+Q!/pMZQ!/jN_67O3Q!/ng/SDm!#},C!/m7[>!#wKN65!-O^$62Q!/l,6!/j_H!#6y$!s+$!#w#/!wP3!-M#'!/j-&21f5O2SDnf!#3N,SDoQ6F!sS+Q!-Il$iO2Q!/i[,!/iBai!/iB/QO9SD!02A$9!#6Z,!#6~$P!s+$!ur%!#7J@!-GPH!{^+!#6o&2~O3e!#a%`63Q6;!$0f,!#`?:!0-b$!#8Y$q!#`J&SDrQDq!#@P~!#@P~!&;x0!#F`=!$'Xf7>!&;g:3O!&|8@!&m#$SDs!#3NI3!#HA/!}7H!&<`3!#}h-0!'Jp%!#}h'0!/t6%2SDt!#9J%83!#AY5!&<Z+30Q?i!&w]3i!#{S$!#Ar'p+01@O4SDu!yt%!s+$!#AxE2~!#Ic~!#Ic\SDv!tm&!#I^$!#Pw'=Jf!&8?-=J!|f&w!vs%xf@!%lk2!|b/=MQ=NQ=OQ=PQ=QQ=RQ=SQ=TQ=UQ=WQ=XQ=YQ=ZQ=[Q=\Q=]Q!'lN$=`Q=aQ=bQ=eQ=fQ=gQ=hQ=iQ=jQ=kQ!'hN$=nQ=pQ=qQ=tQ=uQ=vQ=wQ=xQ=yQ=zQ!'dZ'!'d,$!'cX$!'c'6?kQ!&sI,AvfP!uc%PQ!%g-$!/2N&39O1fOO!%ioW><!/0A4!&Y,$!&A-<2!%iZ&!s`:!%iZ0>;!sN:!/'-/Dy!z5~!z5YO2i3F2HxpB013F!~8$mQ1?QDx!&<:+Z!&>n%Dz!}l-me!'_S'g02[`SD{Q4dQD{QDYQ1H!0/^%!#9p$4d!#9{&SD|O2!sE-!{L+1hQ=JO1SD}!'XD/D!$p0%O!$n}$l!'`o+D|Q7d!sh-!0HA$SD~!sb'!|=%!td,w!td3D[!tY/!t40!%CI%!#FM&!28q$E0!t}-!t,$yO2SE!'ZE0E!-Js$KO1SE2O2SE3!s},!t`%!#E6'!/uG'7dO2SE4Q!-X}'!t>&5O6!zT,E4!t>&6!%t2/E6Q!t6%7!zL$!u/2Y!#a+$?!u%+!0v\'!t`&Y!t`0Y!t`18!t`,!1%y$6SE9!t]'8!sr,SE:!tG3Z!tG'!0}T$E!-H^&l!2P5$6V!t1&;!t1,Z!t1'<Q!0~1'E;!uk$O2SE=!t1-!,$V&!2Tt'E>!t<%!%:_'[f0Q8ng02\=SE?!sX,!2SX'E@!$R9$EAO1O!%N++1[!v/&E>!v$/BQ8DQE>!tn%C!t5,ZQEBQ8nQE?QE>!$Rz$1O4SED!t{,E@!ti&!%<y&\f0g02]QSEEQ1:g02^0SEFQ1!'LQ$SEGQ!u#/]O!2J#+2!%P#/1]!ty'@!ty/H!ty$@!ty%I!tE,[QEHQ!tA$QEGQEAO3O4SEJ!vt6!tA$rO2SEK!vt2]!vt$!tn0^!sS+L!~?%EM!vo1b!tt'K!tt/N!tt$K!tt%O!t0,\QEN!vo'!sW%!vo%P!vo-L!vo2^f0!uO-!tj-_O!2OT+!vZ2g!td'L!td/Q!td$L!td%R!t0,]QEQ!t1-M!vZ%S!vZ6!tA$pO2SET!vZ2_!vZ5`!sS+!&=}$SEV!vZ1l!tt'T!tt/W!tt$T!tt%X!t0,^QEW!vZ'T!vZ-Y!vZ-U!vZ2`!vZ;aO!2XF+!vZ121!td'U!td/Z!td$U!td%[!t0,_QEZ!t1-V!vZ%\!vZ6!tA$nO2SE]!vZ2a!vZ5b!sS+^!-;E$E_!vZ026!tt']!tt/`!tt$]!tt%a!t0,`QE`!vZ']!,v<$!vZ$b!vZ-^!vZ2b!vZ;cO!2cl+!vZ2;!td'^!td/c!td$^!td%d!t0,aQEc!t1-_!vZ%e!#6k2c!#6k&!#ol'cQ1FQE3Q1HQ3`O1SEfO2SEgQD!+xP&lf=Q1FQDg!tP&h!#7-+c!#7-&!+ig,!%Sh$!s%$Eh!#sL$E2O2QEf!#vb&Ej!td3d!td4dQE1QD:!tQ+D!tQ$l!tQ&k!tQ,d!tQ'l!uI3k!#zC+SEm!tA3e!tA67g!#uy+!wN,ZQ1FQ<b!tI&n!tI,e!tI'o!tI3!&q#$!#y},Ep!tN+g02^VSEq!tL&;g02`8Q1Ef0O2SErp,9glob_shzA!1C_$l!xS%f2f3!yZ0Eq!wz$!$E#$3SEs!%=;%!sS%!t8%aASEtO1!s^1tQ1HQ1I!s^'u!s^$g02bdSEv!sc$g02d7!+'<%6!%}o$4SEwQ1lQ!sH&!/'}9c!s+-!s8':1!sg$1SEx!s,%!,Yl,!s$'!su&4I!sH%zO4SE{!t=B!t:'!sv8!si%|!v/1Q!/-&AcQ!tq%O1SE}!sy3SE~O1SF!}~1E~!}o&SF1O4!t9Bc!t0$!t#5F2O1SF!xK1F!~p'SF4O4SF5!#J7'F6O2SF7!#Ru,!#H5&o!zr&,7IBTAB_A!#3G&q!#3G,F8Q8DQEq!zx$F9Q1;Q!z3@QF8QEsO4SF:Q!tD9SF;!{C/eXSF<!{C'!t&C!+ha$:Q!#@c$1HQ3a!%#9$xO3O4SF=!&a6/!s]%3f4!s\/f0!sV&SF>!{0'g=QF<f!-wx%!0\&'!/--&F?O2i3G2vkpB013GO2!vk?4VERS!vh&F<!vh/@Q8DQF<!vh%A!ud=!u<9QF@Q!u$$F?!#Fo$!tW;SFB!#9P,t!vyBF:!#381uO4QF6!uZ?f!#=<'t!uU/C!y?$t!uU%D!t@JQFC!tA$SFE!tD<SFF!uG&F0!uBFFE!~g$!#4+$!~s%|!uZ1!}2$!|1,!ub@!#Mn&E~!ub/G!ub$~!ub%H!t`bQFG!ta$SFI!tdDSF!#G}&F3!v&^FI!v,/4O4!v&PF2!v&/K!{=$2!v&%L!t`eQFK!taFSF!'8&$!#u,&!&`V+1!#xO-B!sI$!#tf'B_!#EK$2Q2}!s3,!#xL-!s;&!#tW3!t6'!+EP'FN!#H#$F!0Ns%FO!st&!sr'hQ!sI&!%'23!sr'!$|x'FP!sr&Q!#bp$FQ!#xp3!sI&!#te0!so'!$}D'FR!sL%!#y&0!s<'!#t`-=G!s:%=G!#y&-!s<'!#y&0!+Ek+!sC'4_QD{Q>=!#XF2!w>+D{Q1!%U#,!&_V&Q=<!#Xg-SFS!we0FS!we-!s3+!we/!s;&!we3!t=24!t=;!#L&$SF!&d2%FU!wz5T!wz8!t/%Bd!sx4V!sx&!-nI%FW!x$5V!x$5!t~26!t~;X!x=8X!x=5D{QBD!s`/Y!sJ%FY!xM/!s<'!sZ+1FQ@s!tD2!xS/!tm%!'8c'FZ!%542:O!%546!&`K&O2QAi!#ul,F[!%5$+!&`o'F\!%5'8;!sG+]!wt&]!wt0SF^!%5-+!sS,_!%518<!sG+!0X}%F!0X}0SFa!%54+!sS,b!%575=!#]a&!#~c,Fc!%5:+!sF'SFd!%5=5>!sd'!s5+!sk,e!t3,!sM'SFf!se0?!s>+!%+~$!#~r+fE!/cg$Fh!vk+f@!#`]$!#Zd$O2SFi!$q|E!%-u0C!%/V7!tK%!/aH'm!/av+o!/`r'O!%-K&!%0c3!%/''!0Nq&!/bF+!sy+l!sy,n!sy7!'y^,Fj!%/076uf2Q?\!%-K36v!%-92ZO4O4SFk!$&8~1!%-<7<Q6{O3!$xX$!$&8'Fl!%$?Y:!/Z6ACsQ6;Q!0q:-Fm!$'%~1?g02hTSFnQ!${Y+?!v%'1O3SFoQ==O3!+Tf,!#4n%p!$`F-6@QCsO3SFq!$'e4!v@Q!#zPF!'zL'71O7SFr!$-C~1?QFo!y+65J!%4:%SFs!uj~!w[2{Q68!wS,yO2SFtO3SFu!'}\1!$2]B!&nn&Fu!sr&E2O2SFvO3SFw!z;+!vvD!t5@7!%&s8!uzWDW!uVZDW!u_'!{G$6?!w~%Fp!$g`,!~0%x!%'Q~!'?Q:!s%7!$4-'7Q1FQ6H!'}H/FyQ1lf:Q4=f!'W_'Fz!$45+!#@E&f9!#@=6!sw&;O2SF{!#?]'!#:&':!094$SF|!$5-/;!#^:%FQDnf<O2SF}!sb2!tA%:!,?$$!zS$~f7!#:w$!u;$F~!yv%G!%i#%!uU$:Q2~O3SG!127&1Ff7f8O2SG2!'~a-QG!tI%{f:!,:b$!#wZ2!v6$G!t_&!s+D!%&~Z!$,x+4=f!$CR%!vT%;O2f;fB!#><%D!4O/$f<f]Q7dfCf:f2fAf1fHf[flOBSG!$$S-!$7i-@i3H2!$|{$3!s>$3!#~2$!#~V@!$8Gqi3I!#\Z&pB213I!s+/i3J4VER!si$3J!s:'K2B!s8%Ki3L3BLO!s3$Li3M3BH!s`%Mi3N2Z!uQ%Ni3O2W!s2%Oi3P2Z!$jY$Pi3Q2W!s2%Qi3R2Z!$jA$Ri3S2W!s2%Si3T2Z!v_$3Ti3U2W!s2%Ui3V3SB!s{%Vi3W3SB!sp%WpB2123Q1hQ<DO1SG5Q8D!s1$O6!#la%!$K=%O1SG6g02i7SG7!s;%QDvQDrO4!#|x'G5!#|m/G5QG6!zE%eO@!~>$!&l5&6O;Q;lQD!/R?$!$\N,O!$_Z6!$]s$OQDHO2SG8!$an%!|q,!$]p-R!#hS,G9!$]u2R!sj&:!#k_$G;O2QD!'2\%!$]e/R!$bJ/Q8FQG9QG;!+~AE!,%C&!#J+%!s;+O!1#F6!+df&!#Uw0!':e+!0v3'!ss&!s;'!%`16!,Bh+G<O2SG=!sy9[!tn2!s;'O!,BD6!+at'G>O2SG?!sy1_!tG-!sy$!';t1!0v{3!sz0O2QG>O!%[q4!0vi<!sD$!%ar'G!#J:$QG@!va0!$M?+!%a&+!+~Y-O!uq%<OQ!%[_7!+[0'!';q5!%`C'!%[_52!%``4<X!sA&a!%[P8!&Ja+GAeQGA!vo,!$Ne&!$Q<2c!#Qc-DgO2Q6b!v`7!%`Y+!#QN,D!'dr%Dj!#Q</!vN,!%`1+!+}]-!%cP%<!%cP9!'C$'!$P^5f!#Pv4!vN,!%_g4<!,AG,!vN8!,$J'GBeQGB!%^x'!&Hm+!+}91i!z?/7]O2Q7^O!%^Z4!+Vo+!+|y7!'Av'GC!z0&C!z05!sP0!z01v!v`&vQ!%^H7!#a0+!%^H3!&H`+GDQ!%^K52!%_'4<!u+'m!%^<8!#a6+GEeQGEQ4|Q=sQ6aQAP!'9L8!+~,'GF!uu&F!uu&!&^YpvQ!+{\15JQFtO3QFv!%-DC!#EO$!tM$!ss%gQE3!uu$!&qo%!#Y]&!&w^$!+z{X!|6'nO1O1SG!'I#$!#Cc$QGG!#~8+!&_<~!&_<cDK!u,+DL!t}&!#p|&FQDM!sD&!#~e,Vf0!#~d6!$}Q$N!si$!&_%,!$rSHG:QD;p!$rS0G8!$HZ/G8!$~T&;!wz$2O2O2Q!$r`>D!$v0$G!s6'7OO2SGHQ1i!$rU~!$rU~!$rUkQ!|NL30f0Q>8O2!|J%!$rU]!#gC'0!wR+I!$j|~!$j|]DVQGH!$r_~!$r_~!$r_~G!$r_UAmQ5HQ!$rQX!0,K$!#Fo%AoQ!$rONp+01AO!$rRQ1FQGI!#5J$!$rZ~!$rZbG!++@$SGJQ!$rJ'GH!#DR2!#5S&Y!}#+KQ!#oB-G!$C|$SGL!#tO$!s6&!#AH0!s;&!$r\3!$I&$SGM!#>C%M!#Dt3!sI&!$r\3E!s`&!'Tu%GN!#A>3!sI&!#xj8\!uD+O!#D|6!s<'!#ng/!sb']!sb+!#yt%GP!sb,dQ!s<'!s\%@u!s4+D^QD`QDaQDcQDdQDeQDfQDhQDiQDkQ!$nrv!$mc~!$mcR7P!$mc~!$mc-!$m<18<!$m5`Q!$lo~!$lo8!}<'!$lok!%t7+!$lo;f!$ld'GQQ4f!$ld~!$ld~!$lda!$kMQQ!#:-N!#h\3!$j~+9!#:05!#d+%Q!$jNU!#AJ~!#AJ[SGR!tm'H!$jN/GK!#Hr0!#Jk$SGSO2O2SGT!$jN~!$jN~!$jN%AqQ!'U`,At!$jN,uO!$jN`!$hm~!$hm[p!$hg1GTQ!$hV:!$fk+GJ!$0924d!#5]&SGUO!$hQ:GKO1SGV!$fP/GV!$hQ:GUQ7!$hQ+!$hH;GS!t[3GLO!$hH@!$h9-E!0nw/QEg!$dA%O!$g|+E4Q!$gS17QEfO2SGW!#id0W!sb+QE9QE:QE<QE=QECQEDQEIQEJQEOQEPQERQESQEXQEYQE[QE\QEaQEbQEdQEeQEiQEjQElQEmQEoQEpQF9QF;QFAQFBQFDQFFQFHQFJQFLQ!$>B57O!$:&3!sF+l!#AE'X!#DG0!2-D&Q2}!s3,!#DD/!$6q&!$>T=!t$%!$6`$SG!1]_%GZ!st&!#DV+!sI&!$>T?!sr%[!sr&\!#Dh%\!#Dh3!sI&!$>T<!so%]!#=;+!#Dh,]!sb22}QGI!y\&I!#DV/!s<&!$>T5!w5,!$>T'1FQ>!#xc&!$>\?Bb!sL2SG^!w^1^!w^/^!w^7^!w^8!$>M5!tw$!t=3!$Cr$SG`!ws&`!ws5_!ws8!u7&e!sx4a!sx&!+PK%Gb!wy5a!wy5!su&g!su4c!x#8c!x#5!sh%?q!sh4d!x?&d!x?0d!x?/!$>F%t!wz81?QFZQF[QF\QF^QF_QFaQFbQFcQFdQFeQ!$:>$!$:+3QFhQ!$9dF!$7b,!$6~D!$5oD!$4~~!w2$!$4y77PO3SGe!%9=$!$4i&!$4[M!$3j~!u+$Ge!t`$!$3Q~!$3Q&Fw!$2R&fO2O3SGf!$0kYGfQFt!$0U,!u%+!$0[~!$0[PFyQ!$0,9!#3u5Q!$/{,!$/j-7YQ!$/Y6G0!#<V%g!$/S/G!#=:+Q!$-U~!$-U-Q!$,l<pB!$,f~!$,fBpB!$,[2!s+$J!s2-!sJ%L!s+$M!s+$N!s+$!$,^$!t^$3!t^$3!t@$3!$-'$T!s+$U!s+$V!s+$!$+Y,GHO1SGhQ8D!s1$!$+Y'!#]<%O1SGiQG7!s6%QGRQGQ!$+T-h!#An0hQG!&Vq$!$+T30O;!'Gw$!#n6$3!{#$30!%tM<i3X2P!{e$3X!sR$!s+%L!%u#@3X!s+%Q1zf0O6i3Y4EBN!wR$3YQ8FQ8RQ8bg02jZSGj!#n>0J!#n>%J!#oE$!s:$HQ1hQ8QO1SGk!$hr/!0Z6$2SGl!0T+$C!|T$!#GF&8GO1SGmf0O2SGn!#Mz+mQ!&5#&!ss1G!ss&oO3!&5;+QBEQ!&ji&!sU1h!sU&pO3!&{F'!tG&iO1SGq!#Hg0q!0Nj'O!#G4&pf0QGpg02l@SGr!t%&!sv$6!ss-hO1SG!/Q[0GsQ8nQGp!st'g02lbSGt!vi1M!vi&MO1Q8iQ1}f2!#PY0C[!$xX/NO1!,rT%!uN$uO1SG!%==&8nQGu!#>>$w!$0u8!2I3'Gx!sZ&!s>+O2Q4]Q4!+tp0Gy!$/i+R!$#n'zQ!$/l-R!t@%{!$0j5T!sY&O!$1_/SG|!s|,!-ib'G}!s|0S!s|%~!-1u,QO2SH!#5:/SH1!$+m+!-fe'H!$0a3UO!$0a6!-bI&O2!t&$!#72&SH!,Vh,!2-C'H4!$0g8!0Re'H5O2SH6Q4=QH!%Ns$!ul'SH!,Vh,!sV,8!+vo8!0Rz'H!,Vh%H!,Vh1H!,Vh,!sS,;!+v1,?!$WI-H!,VY,!-V3'H=!sU-!$?L%2Y!$W:,H>!$,Z/!-9b'H?eSH@QH!%[F,!2-A'HA!$102[O!%[F6!&pP&O2Q6!%[C-HB!w>,!2-1'HC!#I\%G=Q4=QG<!yg0SH!+Id,!$7p'HE!+vU8!0R9'HF!vy&F!vy2G!vy,!sS,H!#HA+9!25F-SH!0TL,!-96'HJ!sU-T!sD&_!vy/K!vy0!%^}'HLeSHMQHL!$1X+!&p$'HN!$1[2!-8[3!s<,!{9&]!vy/O!$1m+!$6>'HPQ4fQ6`!sJ'Q!$1I+!&oU'HR!-Is8c!sG+S!vi&S!vi2T!$1a+!sS,U!z5-b!vi0V!$1U+!+Rc'HW!sU-f!sD&!-7}-HX!$1[/!,'%'HYeSHZQHY!&ht%A9Q4=Q9!+C^'H[!&h]%A<Q4=Q<k!yk&SH\Q6dQ@D!+C}S!$^$&6j!&e^$H]!s:&H]!$]J/H^Q!&eT=!&eN%4!s6&?Z!2$[0!&eM'?\!s?21Q5}O4SH_!&dw~1!0L-0?^Q65O3SH`!#J}'SHa!#K$v!0I]%!-Ke&SHbQ80O7SHc!#MVC!#rXE7!0G#$HdQ!1s{/He!t'g?!0G&+!1~3'Hf!t$C!&^ks!&`5'SHgQ?a!&^c`!sr,hQ:6O7O7SHi!vK`6!&^i0SHj!sua8Q!0F}-SHk!{DL!%w''68!-Rs$Hl!{D+!#Q5u!&^t/SHm!#3mA!0F,67O2f3O2SHn!#5m+o!#@7%4Mf4O2SHpf8O2SHq!#Pr$f6!0EB$Hrf2O2SHs!s=+34!&_W$SHt!%_%/9!&^8%!s7%7:!s7$=!#60$u!ta&7Q2~O3SHv!s6'f!|d$wQ30f7Q1Ff8!-T1$!#D9/!s+D!#QyN!&]8/SHx!&]502m!&-Y${O1O2SHy!35R/HzQ30QHyQ7?O2SH{Q4QQ=o!s_/6!s0+!&\~'<}!#Hb%mO1!$DU+f<fOf]fafup+01hp+02gOASH|!y7$!$0qL!sv$!,zl%!t5%f!#Iq%SH}!#v<~!#v<Xy!s+$K!u1,!#L?$!$8m3GvQ!#Kc1GxQGyQGzQG|QG}QH1QH2QH3QH4QH7QH8QH:QH;QH<QH=QH>Q!#EU$HAQHBQHCQHDQHEQHGQHHQHIQHJQHKQ!#A~$HNQHOQHPQHQQHRQHTQHUQHVQHWQHXQ!#>_'!#>L$!#>9af!&}@<mO3SH~!2A^%!$ue+!1Zi/iO2!1Xo$I0!$v+2!2F18l!$up1O2SI1!t[&I1!#?Z/I2!#?Z'!#>_~!#6y,!#>Q-I3!#7rB!#=]a!#=O$!0WG+I4!t?D!#<oC!#:nD!#:Aa!2eJ%!u',5!v~J3Q5HQ:R!#:3~!#:30I6!#:3J2Q!#9z,I7Q!#9f$Hrf3O2SI8QHtQHuQ!#8o'6f7O3SI!,N5'Ff7!#8p~!#8p4I:f0QHzQ!#8=M!$Ub+@!#8=@I!&TM$!$/:N!#7|~!#7|e2~!#7uN4\!#:V+R!#:V&I!%FV%!st%I<!$ef2!sW'T!sW+=!#\,5!#\&021O2SI>QG~!#\n5U!#\n8I?!sj,!#[|'I@Q!#\n-TO!t#$AQ4]QH6!se1B!$#e&@!t3'!t|%C!uU%!$#h/!sI$V!sI+D!#X^/ID!#XW&2}!s3'SIE!#{30!s>&!$#k6!t'$W!t'+!&7J$SI!+{c%IG!us0Q4hQ!sI&!$#k6!sr$X!sr+!$-X%II!wv%II!#zp3!sI&!$#k3!so$Y!so+!&:u%!#zj0!s<'!$EU2!sb$Z!sb+!$G{%IK!sb,oQ4pQ!s?&SILeQIL!#\y+!-Ro'IM!#a92\O!#a96!'Nk+Q9K!#X~,I!+{X,!-Or'IO!#a9%G?Q4=QG!%j}%!#X@&IP!#\y+!$lp'IQ!#Y6/G!0g'%G@!#X|0IR!#\g+!$kq'IS!$c#,R!#X|-IT!#\g+!'M\'I!#YS,<U!sD&`!#X|,IV!#\g/!#\K'IWeSIXQIW!vg,!&;4'IY!#`b2bO!#`b6b!#`b+9!#\g-IZ!vg,!&;M'I[Q5WQ6c!sJ'\!vW,!$kJ&SI]!zc0D!3Mx%D!3Mx0SI^!vW,!&:|'I_!$j=,!#\U/I`!vW,!'Ll'Ia!sU-f!sD&f!vW/b!vW0!'L]'IceSIdQIc!#`@+!+64'Ie!#`@2!,/+3!s<,!z@&q!vW/f!#`@+!,/+'IgQ4fQ9!-DX&Ih!#`@+!,-i'Ii!z01C!z0&C!vW2j!#`-+!$kq'Ik!yY-u!vW0l!#`-+!'K|'I!106,<y!sD&!,-K-In!#`-/!$k^'IoeSIpQIo!'I|/<!-h7%<!-h7'IqQ6aQ@R!$k%7!%L,+I!-ks%I!-ks'IsfI!%@e$It!#64730!#pV&!x8%u!sh&!$R'$O2f4Q!2i+$R!2i+/IvQ52fS!2i+$Iw!1/eQf!#J926!1|/+!'JG4H~Q!36]&O!36_4[O2!s7&!'Ir+lQ!36I$O3Q!35u$SIx!#J1&!s/8!'IN0SIy!#b{8z!2e?59}O!10%99~!10\-O4O4SIz!#K=~1!&Dk7!'Ho&:yO!1/v4I{!#c-C!$V6~!xM$l!%C\6zO3!320$I|!t|+!tWZ!#JfE!#]s'!#_U`!#cf$<!sr36:O8SI}!u7E!10ea!1-9$!->+K!1,YD!1'SD!1&~b!36e$!u$46B!#O5-SI~O!$4\~!$4\$!#OL$J0!#4wG!36U,!1%U,J1!&K<24!#CG$J2!#>i'f:!#c-%J3!#CS'!#7<$J2!#I~,f5!#:@'J!&ig&!#cR'8!2PW%!-=:4=!1%F2=!1%F'!1%9':f;O3QG!6du%!s+ASJ5!sG>!$5na!#Q5%J6!,3M15!,0l'DO1O2SJ7!#c&/J8Q30QJ7!#c&$J9Q4QQ?K!#HD-!sh$!w?%:!#G`$!t#-6!s0+!#R0'@b!#=/$!+D}$!sh+2}Q!sf&f=f4fOfRfWfefif}p+020!#<i$!#P^$9i3Z!2EL'!%;=$Z!#PM,!#RK5i3[3H19!sQ$[!#Is5m!#=--Q2~O3ei3\3H2!%<[$\i3]3H2!%<6$]i3^3H2!%<P$^i3_3H2!$4J$_!t-%i3`3H18!s3$`!tN$!#Sa~!#SaO!vF&!#Sg&!v#+8i!up-!#di~!#di~!#diJ!#AP3!3'9+m!1Ig%!#d^+!#dH'!'d2'!#dQ/q!#d=2J;!t+&J;!#d=/J<!#|qG!-U[&!#|x&6!#|_6J=!#@gB!#d,D!#w09HbQ?aO7SJ!1>Xa{Q5H!1<=+SJ!#:X`!#us+9O!1By1J@!t$C!#epf!#{aPHg!-Sn?Hh!-Sn%SJA!tiD!#foC!#fBJ:S!wY0!#fB0O!,Gq~[SJB!}JE!#fO,1FQ?cf3!#QN,JCQ1lQHpf9O2SJD!#x+$3@O2SJEQ30Q:Ef8O2SJF!#:y$f8!'XF$5O2SJG!s:+34!2-p$SJH!#=^/<!-Sr2<!-Sr&SJI!td&9!#y_$JJ!s6&8f9O3SJ!$~3&1Ff9!$@p+!4'S,!s+V!#>#T!#=y1L!#h0<9p!#h:XX!2aQ%!#h>-DSJ!0?^N!vG%H}!v@,!#yD~!#yDbF!$FV$O2SJN!t{%!$y#f:!#HK+!&fp?1}O2!$y/'J!%<#,8m!$r3/8m!19X'f6!$r,2!$HR1P!$HR/JPO!+3N,JP!$Gq$!$HL6!$Fj'J!/P-'!s>'O!%RF6!$Ew+!#FZ0R!#iu021O2SJSQIA!#ja5V!#ja8JT!sj,!$Fb'JUQ9:!tV,H!~?$V!s^1!#bC,!$FI'JX!#f+2WO!#f+6!$F+'JYO2!t,$!#4E+!#bF,!sM,[Q4fQ5!7/_&J!#bF,!$FH'J]!#^m/9!'f0%9B!#^m0J!#bF,!$FK'J_!%Qe5!+8;'!#^|,J!#bU,!/?G'Ja!+2m4!#i8+Jb!s8,!sn,c!#bg/!sS,deSJeQJd!%Ut0!xG%f!#f@2!%Uw+!#f@-!$F-'JgO2QHF!v{/h!%U}0!sM%i!#nP%<LQ4=Q9Q!y=0SJj!%Ui0!sZ%k!&|&0T!w3&T!w32l!%Uo0!sb%!/km,D_!v|0n!%Uf0!sU%!/k^,D!vj'!%Ui,SJp!%Ul3!s_%qeSJrQJ!45#,!$FL'Js!#fS2cO!#fS6!$F/'JtO2QH!3U{,SJu!#fV+!sM,v!#mp%>h!vj$c!}m0SJw!#ff+!$F['Jx!zw1!+69%9!+690SJy!#ff+!$F^'Jz!%RT5f!zw7{!#fu+!,r;'J|!+1|4!#io+J!s8-!sn,~!#g//!sS+K0eSK1QK0!#g//9q!#ed$9!$nV$O2SK!+1v0<p!#gP%p!z3&SK3!#gJ/>!#gq%>!#gq'K4!%$G4:UQ!1IO-2oO1fPO3SK!#8W$!%Q`I!tB$!sg%h!,^t2!s<'!1GE+K6!#<Z~!#<Z^!u?/O!1I^7O!u?07eO!%%A/f0O!tg%!,UR/p+01cO;Q8FQ8SQ8ag02nKSK8!$aGFGkQ8nQGl!s;%!$a-&!$`t3Go!$`V'!$^\2L!s~&LO1!$`Z$!#=0AM!#=0/K9O1SK:!#=3+K9O1O2SK;!#=68!4AH'K<!#=6/P!#=604r!#<;1K!,|1,!2mQ&SK!,|10!$_H$!#=64S!#=68K?!$__0!te%@QG{!tV,5!+I=1SK!%d;,!#?R'KB!#=32T!#5J-6PO2!sp$!~J+KC!#8|+!$&<'K!/1F&H0Q4=Q6Q!#580K!-Ui,!#?5'K!-Ui0H!-wO%H5!#580K!$Yk,!#?9'KH!#4R+JY!#5%-K!$Yk,!#>h'K!/1I-!w9'X!#4o,K!$Yk0!#>}'KLeSKMQK!$#k,!3en'KN!#<h2ZO!#<h,6VO!/9h,!$^D&!vg/O!vg,!$^c'KP!$+7/6W!#5?$6W!#<m0K!,|B,!$^J'K!,|B0G!+#s%G<!vo2!,|B+!#?,+K!,|B,J!'9_/K!,|3+!#>\+K!,|3,9!3kp&^!vo/!,{|/!#>a+KXeSKYQK!3gL,!$$p'K!,{|2!'=w,1iQ6\O!0%%,!$$m&!vo/[!#<j+!$%4'K\!$eo/6!&>4%6]!z`2]!#<r+!$^@'K^!z`06!44@%6!44@0SK_!#<r+!#?2'K`!z`-t!vo0a!#<c+!#>a'Kb!$]b,c!#>K+!s\,c!#<Q/!#>f'KdeSKeQKdQ4|Q9hQ6aQ<hQ6dQ>u!#;X4HmQ!$Lf3l!$Lf$z!#5Q$f!#hb/KgQ30QKf!#hb$KhQ4QQGD!s_/6!s0+!#R;+y!#6l%lO!$Lf&l!#R;%\f`!,tm$gp+02fOASK!#:[$!$LfQ!04<%!t5%e!#j4&Kj!$Lf~!$Lfi!#:I$!$;o3K:Q!#9m1K<QK=QK>QK?QK@QKAQKBQKCQKDQKEQKFQKGQKHQKIQKJQKKQ!#4U$KNQKOQKPQKQQKRQKSQKTQKUQKVQKWQ!}0%KZQK[QK\QK]QK^QK_QK`QKaQKbQKcQ!ycLI6QI:f0QKgQ!y0N!x~'!y:,!y0;!vk%!$AYN!xo~!xog2~!xhO4\Q8!1KN$!sb's!$AG:S!#pc-!#>30!#mT/4_Q!$Ai%!#:X+IC!#P;/!$@3%!$?Y%C!#:R1Q4e!s;'!#:E/I!/H<%IE!tQ0Q4h!$@,+!#:8,I!-lZ%I!-lZ0Q4k!$?h+!$>t,I!%Ud,!sP'm!$?F42}!$>v'IJ!sP,!$>P$!'Si%KleQKl!$tK0!#6E$m!#A=2[!#9r-9HO2QJ!%~U,SKn!$t<0!sl%o!#9c/9K!#LW%K!#9c1p!$tD0!sb%q!$7?0!-:p%G!-:p1Kr!$t20!sb%s!#WP5!'SY+!#9r,t!$tA0!sd%u!$7N,O!sD&!$tA-Kv!$tA3!s_%weSKxQKw!vo,!#TO'Ky!#AT2!$tA+21Q9ZO2QD!vo0z!vo,!#T\'K{!y~09!#=T%9!&Tb1K|!vo,!$?,'K}!z306!%As%6!-k@1K~!vo,!$?E'L0!#V],!4eJ-SL1!v`,!$?8'L!&&O-c!sD&!$t8-L3!v`0!$?B'L4eSL5QL4!#AE+!#T6'L6!#AE2!-wp/9nO2QJ!/S0-L7!#A6+!#T1'L8Q4fQK!ud'L9!#@v+!$>v'L:!z907^!vH%7^!vH1L;!#@v+!$?6'L<!#Vj5!-w16L=!#A,+!$?8'L>!z9-!4d6&!-w1-L?!#A,/!$?B'L@eSLAQL@Q4|Q<zQ6aQ?6!$>F8!&d>'L!2TC%L!2TC&SLCQ!$>?92o!$>?/LD!sa&!$NP&!$>?$IvQ52QIwQ4UQJ0Q!$'y34!$'y'CO!sm$E!#B=/LFQ30QLE!#B=$LGQ4QQA[!$'y/4!#@k&L!'^v&!t#,6!s0+!#<P'?H!vG%!&c2$!sh+2}Q!sf&!$'y,dfhf|p+01o!vD%!$'y%p!$'lEp!$'e:l!$'e4!sR$\!s+$]!s+$^p!$'I,p!$'B~!$'Brh!uM-!#CE~!#CE~!#CE'JBQJL!#CE<9p!#COXWfX!#CS3DSLI!vk$!#tnNKj!#tn~!#tnoh!tx-Q!#sK/i!#sK+JNO2O2f5!#]9AO!#]9/LJ!#sC-LJ!#sC<!#[L'L!0a$'!s>'!#]3/u!#[[1LLQI>QI?QI@Q!$]P%!xs$!#ZE'L!$Xz3VO!#qt6!#Z:&O2QH!&UT-L!$Xz,!#Z^'L!$Xz&JVQ4=QH!&UP$!#9`+!$Xz,!#Zc'L!$Xz04~!#:D$4~!#:D1!$Xz,!#Zf'LS!#AW5Y!#:D6!$Y1,!#rg'L!%3^-E!sD&Z!#:D-!$Y10!#E+'LWeSLXQLW!$\r0!#9I$!$Y13!$\r+!#qo-!#ZA&O2QG<!vv/Z!$\r0!s{%[!#Af/H!&>[%HF!#Af0L\!$\z0!sb%!$YI09!&y+%9!&y+0SL^!$\z0!sb%_!$`v0!sD$!#r:&!v~0`!$]10!sd%!$YX,9!4D\&!$]1-Lb!$]13!s_%ceSLdQL!$YX,!#Z['L!$YX3bO!#r'6b!zv,6!4M=,SL!$YX,!#Zt'Lg!#IW/HS!v~&S!z~2!$Yp,!#[%'L!$Yp09!&I:%9!&I:0SL!$Yp,!#[+'Lk!#BD5e!z~7!$Z#,!#rn'L!$Z#,9!2cU,!s\,!$Z#0!#EY+oeSLpQL!$Z#0J!#q4%J!#q4'LqQ6aQ=dQ6dQAC!#q@Dn!#q@%L!+Y`$!#q@Tg!#q@7g!#o#-Ls!#q@~!#q@jN!#q@7N!u?0t!#q@7!#q:0_!#q:%UQ8`Q!%SVLTO1SLu!%R20!'$\%Lv!%SV7HO1SLwf0O2SLx!#q`'Lw!%SV9!$m>%Ly!%SVG:!+$L$SLz!%SV3:]O1SL{!%SV/L{!%SV8LzQ!%SQ'!sq$!%SQ,:\O1SL|!w;0L|Q8nQLz!#sn;!%SL-:]Q21!%SLE:bO2SL}!uG&~O1SM0!#=a,!2Q-$M1!$I#~!$I#~!$I#6!%ET,!%+xD!%CRD!%+#D!%A{D!%'R~!%'R+!%>@ZmO3SM2!%'3~!%'30M3!x0CoQHqQHs!%&k+!%<P/:bO!#b>1!s+D!%&^\M4Q!%:ti!}A$M5!%:t~!%:tm:]!#gJ3M0Q!#30~!#30~!#308!%9&O!%81f!%7\~!%7\N!%7/Qp!~z~!~z3!%7/B!%6q$!%6g-!%6[0!~{~!~{67Q!%5ZU!~b~!~bg2~!~[>\!#Uz0!#5&$!0~R$!uT'8!#s#1!2S$'!w=/!#3M/LKQ!#UW5!t6'U!t6+!''>$!%4%9!sI%:!#Qr/M:!#Qk&2}!s3'SM;!#sQ0!s>&!%4%?!t'%!%8$$SM=!#K@$M!%7_0Q4hQ!sI&!%4%?!sr%!&S:%M?!vW%M?!#t33!sI&!%4%<!so%!'t4%!#tE0!s<'!%4%;!sb%A!sL%MA!sb,oQ4pQ!s?&SMBeQMBQIMQINQIOQIPQIQQIRQISQITQIUQIVQ!%0d$IYQIZQI[QI\QI]QI^QI_QI`QIaQIbQ!%,W$IeQIfQIgQIhQIiQIjQIkQIlQImQInQ!%&J'!%&/-IsQ!%%S>:b!#j:&M!&q7%M!#x|&!%%S'Q!%%S/MDQ52fR!%%S$ME!%%SJ!%#\,!$~fD!$}O~!$}OIM2Q62Q!$}6~!$}6'!#Di'!t1+!$|=/!$xn~!$xn1MF!x:H!$xX6!{v%GQ!$xG3MGO2Q!$x4'!$vp~!$vp%MHf0QJ8Q!$v:;!ty%!&?]&G!$v:X!sf&!#q?%U!$v:<!#8r,!#:v;pB!$u~=!}Y+!#q?~!#q?~!#q?::!&Dh,!#GP~!#GP~!#GPJ1?Q!$t@,!$sWf!$s8D!$rcD!$r'~!$r'+!$q+~!$q+3q!$q+~!$q+@MJ!xsFCQJDQJEQJFQJGQJHQJIQJJQ!$o?0!~Q,!$o?~!$o?CMKQ!$n0UM5!u1,!#x@~!#x@d!#4/%SML!$n0l!%;#,!$n095W!$n$'MM!y,$lQ30Q:_!$n$/:!'mV'!$n$H!#:s$!'mM%MO!#yf-MO!#yf3JQQJRQJSQJTQJUQJWQJXQJZQJ[QJ\QJ]QJ^QJ_QJ`QJaQJcQ!$hE$JfQJhQJiQJjQJkQJlQJmQJnQJoQJpQ!$d}$JsQJuQJvQJwQJxQJyQJzQJ{QJ|QJ~Q!$a<'!$`y$!$`^$!$`C7rQ:tQ!$`1O!$_Z~!$_Z`!$_'M[!#lo%VQ8_Q!$^~HLuQ8nQLv!$^~0!#lD3Ly!$^~G:\Q21!$^~E!#JW,PO1SMQ!z--!5[A$MR!$/p~!$/ptM3QM4Q!$Q@i!}E%S!$Q@~!$Q@m:\!#WU4QQ!x/~!x/y6QM7Q!$P?U!wn~!wng2~!wg>\Q!#tK%!sP&L}!#\+1!#8b%!#\+=!#H%4!#\+-T!#KI/!#\%'M9Q!#[o/!'`a&!tA$!2[D'!#[l-!#\k&!#[l,M!3JA$QM;!tr0Q4h!#\C+!#[O,M!4r~%M=!#[24!#[~&!#[2,!#[F&!#Zx1!#[\22}!#[4'M@!#Zf2!s?%SMTeQMTQKmQKnQKoQKpQKqQKrQKsQKtQKuQKvQ!$Lr$KyQKzQK{QK|QK}QK~QL0QL1QL2QL3Q!$I\$L6QL7QL8QL9QL:QL;QL<QL=QL>QL?Q!$FO7!$EzA!#75,!+#e%M!+#e&!#Zf$MDQ52QME!|7$FQMHf0QLFQ!$ED;!#4o$!+#D%!#S'$!$EDT!sf&!#S',!$ED=!#S'[l!#S'~!#S'~!#S'G\!uM-!#7I~!#7I~!#7I+JQMKQ!$D5UM!+0i%!#Js~!#Jsi\!tx-Q!#IX/]!#IX+MLO!$D5=!#m#%SMW!#I>/W!#I>3!#lg4LMQLNQLOQLPQLQQLRQLSQLTQLUQLVQ!$?l$LYQLZQL[QL\QL]QL^QL_QL`QLaQLbQ!$<8$LeQLfQLgQLhQLiQLjQLkQLlQLmQLnQ!$8\'!$8ACrQ:tQ!$8/O!$7X~!$7X`!$7%GW!#I8%XQ8^!$7%MWO1SMX!$640!$x<$SMY!$7%7JO1SMZf0O2SM[!#Ic'MZ!$7%9!$d%%M\!$7%H!%oI$SM]!$7%4vO1SM^!$7%/M^!$7%8M]!$7%+!sq$!$7%-uO1SM_!$7%/M_!{O$]!$7%Hv!$7%Iz!#;b'`O1SMa!|a-`!#Kq$b!$6~~!$6~~!$6~~!$6~~!$6~~!$6~R;3O3SMc!$'&~!$'&1d!$6~azO!$'%~!$'%1e!$6~kzO2SMf!$6~~!$6~nv!#N14aQ!#30~!#30~!#308!$6~~!$6~~!$6~~!$6~5;6!~z~!~z3g!$6~b!~{~!~{5h!$6~Wf!#Yf~!#Yfg!~[M!&EZ2!#5<$!%qV%!uf&i!&EZ>!sW%!'~70!#W'%!$78?!s]$!&mj$!$78:!sI$l!#ZG0!-Wa'2}!s3'SMm!#ZJ1!s>%!$78@!t'$n!sg&o!#Vs%o!u=0Q4hQ!sI&!$78@!sr$!%Ne$SMq!#[+%q!#[+4!sI%!$78=!so$r!sL%!#[>1r!sb2!$783!sb$!%0:%Ms!#[P2!s?%SMteQMt!$78~!$78b!#Fl+!&9e%M!&9e0!$zL,!$6x~!$6x~!$6x@c!$6x~!$6x0c!$6x~!$6xOv!$6x\!{^$w!$6x5w!$6x~!$6x6x!$6xB!ty$y!}Y%!$6x[!sf%!&-4DpB!%%9]m!}A/!#bs~!#bs~!#bs;v!uM-!#GJ~!#GJ~!#GJI!$6x~!$6x~!$6x~!$6xv;7!$6x~!$6xAz!$6xkz!$6x~!$6xL{!$6xWf!u1,!#k'~!#k'e!#4/$SM|!#k-6x!$5`0x!#A5%!$5`J!#Aw+}!#kE/}!$5]~!$5]x;8Q;:!$5]~!$5]~!$5]]S!#kK%YQ8]!$5]IMX!xS$Y!$5]0!#jx3M\!$5]Hu!$5]I!z',~O1SN!$xj,M!$xj$N1!#x1~!#x1udQMe!$5]kzO2SN2!$5]~!$5]nu!#V43N0Q!x/~!x/ygQMh!$5]V!wn~!wng2~!wgO4\!3zl&!sb'{!%^v>!}~+!#Z`1!$5l1!#[,%!$5],kQ!#Z</!'IZ&Q2}!s3,!#Z9/!#[8&!$5]-!/3,%Mm!tQ0Q4h!#Zh+!$5]-o!#YW%o!#YW4!#ZK&!$5]-p!#Ic+!sP'm!#Z%42}!#YY'Mr!#Y32!s?%SN3eQN3!$5]~!$5]b!#75'N4!vr%N4!vr&!%TY4MvQMx!$5]BzO2SN!$R0%!$5]Z!sf&!%S{~!%S{%!#Qh~!#Qh~!#QhDu!uM-!#7I~!#7I~!#7I+zQM{!$5]VN!#Kc,!#IX~!#IXeu!tx-!#IU0!17/,M|O!%RlJ!~9-6!#IM-N6!$5l~!$5lx!#IM$!$5l~!$5l~!$5lVO!#IG%[Q8\!$5lMZO1SN7!$4w0!67d$SN8!$5l7LO1SN9f0O2SN:!#Ir'N9!$5l9!0GU%N;!$5lG;!+3A$SN<!$5l3;<O1SN=!$5l/N=!$5l8N<!$5l+!sq$!$5l,;;O1SN!5Z,0N>!{O$<!$5lG;<Q1i!$5lE;C!+#'%SN?O1SN@!|a-?!#L$$A!$5l~!$5l~!$5l~!$5l~!$5l~!$5lSOO3SNB!$%p~!$%p0NC!$5l`;CO!$%o~!$%o0ND!$5lj;CO2SNE!$5l~!$5lm;<!#N@4@Q!#30~!#30~!#308!$5l~!$5l~!$5l~!$5l6!'Uu~!'Uu1NF!$5la!~{~!~{6G!$5lV!~b~!~bg2~!~[O!$5l2!#5<$!&$K%!uf&H!$5l>!sW%!%5{$!$5lM!s]%!'O^&!$5l7!sI%!+q40N!+p|&Q2}!s3'SNL!#ZY0N!+q48!t'+W!t'+!+q6$SNN!#W&%!$kI0Q4hQ!sI&!$5l?!sr%!+pQ$SN!6Va%NP!#[;3N!+pt2!$5l2!so%Q!#SH+!sb'mQ!s<'!$5l;!sb%!,kj%NR!#[_1!s?&SNSeQNS!$5l~!$5la;C!#PL'!2\_%N!2\_&!$5l~!$5l~!$5lPNB!$5l~!$5l/!#Dc'!t1+!$5l~!$5l>NU!$5l[!{^%V!$5l4NV!$5l~!$5l5NW!$5lA!ty%!+a;%!$5lZ!sf&!$5l~!$5l%!}A+!#c&~!#c&~!#c&:;<!uM-!#GJ~!#GJ~!#GJI!$5l~!$5l~!$5l~!$5lw!'7l~!'7lANY!$5lj!#\Z'!$5l~!$5lDNZ!$5lVNE!u1,!#k:~!#k:d;<!#`_%[!#k=%GQ!wm$lQ30Q;>!$5l/;!'mn&!$5lI!x1+SN\!#kE/\!$5l~!$5lyTQ;V!$5l~!$5l~!$5l]KO;!$5cIN7!xJ$8!$5c0!#jo3N;!$5cG;;Q1i!$5cE!yz-]O1SN^!y}-]!#ha$_!#x7~!#x7tNCQND!$5cj!#Cn$`!$5c~!$5cm;;!#V'4^Q!x/~!x/yFQNG!$5cW`!#Zl~!#Zlg!wgM4\Q;!&kG%!sb&D!$5c>!#IX'!$5c@!#Z|%!#ZE+N!/?w0!#Ze%!#Z3%!/?t6N!/?t5N!3{b%NL!tQ0Q4h!#Z_+!#Yk,N!,L$%N!,L$4!#ZB'!#YN,N!,Kn7N!,Kn5!#YP&NQ!#Y&2!s?%SNaeQNa!$5c~!$5ca!#Y&,!/?a%N!/?a&!$5c4NUQNW!$5cA!#4o$!&#t$!$5c\!sf%!$5c~!$5c%!#Q_~!#Q_~!#Q_D;!uM-!#7I~!#7I~!#7I+YQNZ!$5cW`!#IO~!#IOo;!tx-!#IL0<!#IL+N[O!$5cJ!#BH,d!#ID/d!$5c~!$5cyTQ;V!$5c~!$5c~!$5cWJ!,&Z+!s$5!8n,%Jp+02HO2ei3a3NW!uT$3ai3b3NWs!s3$bi3c3FR!'tf$ci3d6FS!#Si$213di3e2A!,,p$ei3f3SB8!te$fi3g3SB7!s3$g!/uv'!53^$0!/yd2i3h3SB6!sS$h!sSEi3SB!/w+$i!/vx1!sS6j3SB!,,R$j!sSEk3SB!/|i$k!sSC!sL$W!sLHV!sL?2!tG$l2B!,1\$li3m3VSZ!s_$mi3n3IN!xR$3n!v7Eo2cf!sR$o!sR7!/z0$!sF$0i3p5VLOC!s5%p!v8Eq3FKA!sS$q!sSEr3FKR!sS$r!sSEs4TOP'!sT$s!sTEt3INB!sS$t!sSEu4FR3!|6%u!sTEv4AB4!zp%v!sTEw3AA!tW%w!sSEx3ALS!sS$x!sSEy3ALO!sS$y!sSEz3A!uX&z!y|E{4AOK!~5%{!sZ$U!s+$T!ypC!sL$S!sLHR!u%C!sL$Q!sLHP!sLHO!sLHN!sLHX!w7E|2P!#4&$|!sR'1!sR<}2P!#4%$}!sRE~2P!#4$$~!sRD402P!xb$40!sRE12P1!sR$1!sR?2!ux'Ki422!06H$42i432!05S$43i442P!{&$44i451P!s1$5i462S!t/%6i473AO!sn$47i482jc!s2$8i493jst!s3$9i4:2m!~N$4:!ts$oi4;1F!s7$;o").
Qed.

  (** a call that writes only [X] among the caller's client addresses (a block of LA, or the hooks' counters) keeps
      presFA over V's window (    of          's AU_A14_proof.presF_callA14, itself 11-15 A_copyTA.presF_callXA) *)
  Lemma presF_callA24 : forall F RNG RNG' s s' LA LBL NL sp m m' (X : Z -> Prop),
    actx_siteA F -> AMI.AHEAP AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (AM.LBa F LA LBL) m ->
    AMI.AHEAP AI (ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (AM.LBa F LA (NL ++ LBL)) m' ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 -> AMI.aclient_addr (AMI.aci AI) (AM.LBa F LA LBL) sp a ->
       ~ X a -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG RNG' s s' LA LBL NL sp m m' X AOK HP HP' SPL SPS ZP XB a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XH : forall x, X x ->
                 (exists b, In b LA /\ ab3_addr b <= x < ab3_addr b + ab3_size b /\ AB.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
                 \/ (A_DSLC_LO <= x < A_DSLC_HI)).
    { intros x Xx. destruct (XB x Xx) as [(b & Hb & Hr)|Hh]; [left| right].
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        exact (proj1 (AM.blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XLT : forall x, X x -> AB.AIMG_HI <= x < ATOP \/ x < AddrAU.img_hi).
    { intros x Xx. destruct (XH x Xx) as [(b & _ & Hr & BK)|Hd]; [left| right].
      - unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK |- *. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [(b & _ & Hr & BK)|Hd].
      - unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in SR. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SR. lia. }
    assert (APX : forall b, In b (AM.LBa F LA LBL) -> (forall b', In b' LA -> b <> to_ablock b') ->
                  forall x, AB.ab_addr b <= x < AB.ab_addr b + AB.ab_size b -> ~ X x).
    { intros b Hb NE x Hx Xx.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold AB.AIMG_HI in B0.
      destruct (XH x Xx) as [(b' & Hb' & Hr' & _)|Hd]; [| unfold A_DSLC_LO, A_DSLC_HI in Hd; lia].
      assert (IN' : In (to_ablock b') (AM.LBa F LA LBL))
        by (apply AM.In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb').
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb IN' (NE b' Hb')) as DJ.
      destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XLT a Xa); unfold ARM_STACK_A in *; lia.
    - assert (INq : In (to_ablock bq) (AM.LBa F LA LBL)) by (apply AM.In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock bq); split; [exact INq|]|].
      + destruct bq as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      + apply (APX (to_ablock bq) INq); [| destruct bq as [[p A] k]; unfold ab3_addr, ab3_size in Hr; cbn in Hr |- *; lia].
        intros b' Hb' E. unfold AM.LBa in ND. rewrite map_app in ND.
        apply (nodup_app_apart24 (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL) ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb'| exact E].
    - assert (INq : In bq (AM.LBa F LA LBL)) by (apply AM.In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold AM.LBa in ND.
      apply (nodup_app_apart24 (map to_ablock (ac_lb F ++ LA ++ LBL)) (ac_fk F) (to_ablock b') bq);
        [exact ND| apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hb'| exact Hb| symmetry; exact E].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (AMI.AI_aci_img AI iv Hiv) as HI. pose proof (AMI.AI_aci_lo AI iv Hiv) as HL.
      unfold AB.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]|].
      intros Xa. destruct (XH a Xa) as [(b' & _ & Hr' & BK)|Hd].
      + unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK. lia.
      + apply NA. left. exact Hd.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(bq & Hb & Hr)]; [lia|].
        pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (AM.In_LBa_fk F LA LBL bq Hb)) as (HB0 & _ & HB).
        unfold AB.AIMG_HI in HB0. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP
                      (AM.In_LBa_fk F LA LBL _ Hb) HP' (AM.In_LBa_fk F LA (NL ++ LBL) _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply AM.In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of.
  Qed.

  (** a call that keeps every client address at sp but X keeps librepAx's own footprint outside W: X lies in the hooks'
      counters, in W, or in target_run's fake frame (11-15 A24A.v libkeep24,     at the AU names) *)
  Lemma libkeepA : forall F LA LBL sp (m m' : word -> option byte) (X W : Z -> Prop) (d : DS) ps HA L RNG st L' RNG' st' LB',
    actx_siteA F -> AHEAPa L RNG st (AM.LBa F LA LBL) m ->
    (forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA LBL) sp a -> ~ X a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    (forall a, X a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a \/ W a \/ (ac_fr F <= a < ac_fr F + 1128)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (AM.LBa F LA LBL) LB' ->
    LRA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    LRA.keepsA m m' (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.lib_fpA tfpA d ps LA LBL HA a /\ ~ W a).
  Proof.
    intros F LA LBL sp m m' X W d ps HA L RNG st L' RNG' st' LB' AOK HP ZP XB HP' INC LX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (BA.frA_facts F AOK) as (cf & INFr & FSr & FBr & F8r).
    assert (FBK' := FBr). unfold AB.ablk, AB.KLS, AB.AIMG_HI in FBK'.
    assert (INF : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)) (AM.LBa F LA LBL)) by (apply AM.In_LBa_fk; exact INFr).
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (AM.LBa F LA LBL))
      by (intros b Hb; apply AM.In_LBa_l; apply in_or_app; right; exact Hb).
    (* a heap block of LA / LBL: client, apart from the frame and from the hooks' counters *)
    assert (KBL : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ W a ->
                  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                  /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros [[p A] n] a Hb Ha HW. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb)) as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold AB.AIMG_HI in B0.
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (INB _ Hb) INF ltac:(discriminate)) as DJ.
      cbn in DJ.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, n)); split; [exact (INB _ Hb)| cbn; lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|[Hw|Hf]]; [| exact (HW Hw)| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'))
                  = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'))
                  /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None
                      -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP (INB _ Hb) HP'
                  (INC _ (INB _ Hb)) Ha) as [E Wv].
      split; [exact E| intros _; exact Wv]. }
    (* dsl.c's statics and ihdr: client image, apart from the hooks' counters and from the frame *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    assert (KST : forall a, LRA.statics_rngA a \/ LRA.ihdr_rangeA a -> ~ W a ->
                  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                  /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha HW. destruct ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      unfold LRA.statics_rngA, LRA.ihdr_rangeA in Ha.
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|[Hw|Hf]]; [| exact (HW Hw)| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (LAI : forall b, In b (AM.lib_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply AM.In_lib_arenaA; exact Hb).
    assert (PAI : forall b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.pay_arena_In; exact Hb).
    assert (LBI : forall b blk', LRA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.bmapA_In; exact E).
    (* a slot's footprint: its payload in a payload-arena block, its state's blocks in LBL, their shadow *)
    assert (SLF : forall j a, (j < 16)%nat ->
              LRA.slot_fpA (LRA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (nth j ps 0)
                (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) a ->
              exists b, In b (LA ++ LBL) /\ ((ab3_addr b <= a < ab3_addr b + ab3_size b)
                                             \/ exists a', ab3_addr b <= a' < ab3_addr b + ab3_size b
                                                           /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')).
    { intros j a Hj HS. pose proof (SLOTS j Hj) as SR. unfold LRA.slot_repA in SR. unfold LRA.slot_fpA in HS.
      destruct SR as (_ & _ & SR).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p
                  (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))
        as [[bs|bs|z ds|z st0]|]; try contradiction.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia.
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold LRA.fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold LRA.fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]].
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold LRA.fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold LRA.fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]]. }
    intros a Ha0 [[HST|[HT|(j & Hj & HS)]] HW].
    - exact (KST a (or_introl HST) HW).
    - destruct (TFP m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)];
        [exact (KST a (or_intror Hi) HW)|].
      exact (KBL b a (LAI b Hb) Hr HW).
    - destruct (SLF j a Hj HS) as (b & Hb & [Hr|(a' & Hr & ->)]); [exact (KBL b a Hb Hr HW)| exact (KBS b a' Hb Hr)].
  Qed.

  (** a library call that keeps every client address at sp but a library set X (A_pendGLA.call_X_okLA) and one range
      [l, h) of target_run's locals band, mapped before and after: the invariant after it and presFA over winArmShA
      (11-15 A24A.v close_callF24,     at the AU names: F itself, the band close by ArmBandA). A hybrid memory (as before
      on [l, h), as after elsewhere) splits it: A_pendGLA.minvc_close_callLA up to the hybrid, BA.minvo_bandA from it *)
  Lemma close_callA24 : forall F RNG RNG' (d d' : DS) s s' (m m' : word -> option byte) c LA LBL NL errv sp (X : Z -> Prop) l h,
    actx_okA F -> AM.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    ac_fr F + 32 <= l -> l < h -> h <= ac_fr F + 480 -> (forall y, l <= y < h -> U24 F y) ->
    (forall x : word, l <= bv_unsigned x < h -> m x <> None /\ m' x <> None) ->
    (forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA LBL) sp a -> ~ X a -> ~ (l <= a < h) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL X ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
    AHEAPa (ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (AM.LBa F LA (NL ++ LBL)) m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s ->
    VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d' c -> VmRepA.vm_wf d' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d ->
    LIB m' d' (pws c) LA (NL ++ LBL) -> AM.arena_blocks_ofA d' LA ->
    AM.MemInvAo LIB hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv
    /\ presFA AI F (winA24 F) m m'.
  Proof.
    intros F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X l h AOK MO SPL SPS FPLE L0 L1 L2 LU MPH ZP XOK XB
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC LR' ARB.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (BA.frA_facts F AOKs) as (cf & INFr & FSr & FBr & F8r).
    assert (FBK' := FBr). unfold AB.ablk, AB.KLS, AB.AIMG_HI in FBK'.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0 & _).
    fold (AM.LBa F LA LBL) in HP.
    (* the hybrid: [l, h) as at m, the rest as at m' *)
    set (mh := fun x : word => if ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool then m x else m' x).
    assert (EIN : forall x : word, l <= bv_unsigned x < h -> mh x = m x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with true; [reflexivity|].
      symmetry. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
    assert (EOUT : forall x : word, ~ (l <= bv_unsigned x < h) -> mh x = m' x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with false; [reflexivity|].
      symmetry. apply andb_false_iff.
      destruct (Z_le_gt_dec l (bv_unsigned x)); [right; apply Z.ltb_ge; lia| left; apply Z.leb_gt; lia]. }
    assert (WVS : forall (mm : word -> option byte) x, mm x <> None -> wview psegs mm x <> None).
    { intros mm x Hx. unfold wview. destruct (mm x) eqn:E; [discriminate| contradiction]. }
    assert (WVE : forall (m1 m2 : word -> option byte) x, m1 x = m2 x -> wview psegs m1 x = wview psegs m2 x)
      by (intros m1 m2 x E; unfold wview; rewrite E; reflexivity).
    assert (MUh : munch [(l, h)] m' mh) by (intros x Hx; cbn [outside] in Hx; apply EOUT; lia).
    assert (MUh' : munch [(l, h)] mh m') by (intros x Hx; cbn [outside] in Hx; symmetry; apply EOUT; lia).
    assert (WMh : wmono psegs m' mh).
    { intros x Hx. destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1];
        [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - rewrite (WVE mh m x (EIN x ltac:(lia))). apply WVS. exact (proj1 (MPH x ltac:(lia))).
      - rewrite (WVE mh m' x (EOUT x ltac:(lia))). exact Hx.
      - rewrite (WVE mh m' x (EOUT x ltac:(lia))). exact Hx. }
    assert (WMh' : wmono psegs mh m').
    { intros x Hx. destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1];
        [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - apply WVS. exact (proj2 (MPH x ltac:(lia))).
      - rewrite <- (WVE mh m' x (EOUT x ltac:(lia))). exact Hx.
      - rewrite <- (WVE mh m' x (EOUT x ltac:(lia))). exact Hx. }
    assert (MIh : mem_inv psegs mh).
    { intros x b Hx. unfold mh in Hx.
      destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool; [exact (MI0 x b Hx)| exact (MI' x b Hx)]. }
    assert (HPh : AHEAPa (ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (AM.LBa F LA (NL ++ LBL)) mh).
    { apply (AMI.AI_frame AI _ _ _ _ m' mh [(l, h)] HP' MUh WMh).
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left.
      exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)).
      split; [apply AM.In_LBa_fk; exact INFr|]. cbn [AB.ab_addr AB.ab_size]. lia. }
    assert (AEFh : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT mh d').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_lib.aef_cells_munchA [(l, h)] m' mh d');
        [exact AEF'| exact MUh| exact WMh|].
      intros X0 n0 HX. cbn [disjoint_from]. split; [| exact I]. unfold PAEF_BLOCK, PAEF_EXT in HX. lia. }
    assert (RTh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mh).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch [(l, h)] m' mh);
        [exact RT'| exact MUh| exact WMh|]. intros x Hx. cbn [outside]. split; [lia| exact I]. }
    assert (STh : stk psegs mh (ac_lo F) sp).
    { eapply stk_transport_disjoint; [exact ST'| exact MUh| exact WMh|]. cbn [disjoint_from]. split; [| exact I].
      unfold ARM_STACK_A in *. lia. }
    (* the library's domain misses [l, h): the frame is apart from every heap block; DSLC is image; shadows lie in the
       shadow region *)
    assert (NDOM : forall a, 0 <= a < 2^64 ->
              (in_ablk3 (NL ++ LBL) a \/ in_ablk3 (AM.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
               \/ (exists a', (in_ablk3 (NL ++ LBL) a' \/ in_ablk3 (AM.lib_arenaA LA) a')
                              /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
              ~ (l <= a < h)).
    { intros a Ha HD Hr.
      assert (BLK : forall b a0, In b (ac_lb F ++ LA ++ NL ++ LBL) -> ab3_addr b <= a0 < ab3_addr b + ab3_size b ->
                    a0 < ac_fr F \/ ac_fr F + AF.fk_fsize cf <= a0).
      { intros b a0 Hb Hab.
        assert (INb : In (to_ablock b) (AM.LBa F LA (NL ++ LBL))) by (apply AM.In_LBa_l; exact Hb).
        assert (INf : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)) (AM.LBa F LA (NL ++ LBL)))
          by (apply AM.In_LBa_fk; exact INFr).
        pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' INb INf ltac:(destruct b as [[??]?]; discriminate)) as DJ.
        destruct b as [[p0 A0] k0]. unfold ab3_addr, ab3_size in Hab. cbn in DJ, Hab. lia. }
      assert (INL : forall b, In b (NL ++ LBL) -> In b (ac_lb F ++ LA ++ NL ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; right; exact Hb).
      assert (INA : forall b, In b (AM.lib_arenaA LA) -> In b (ac_lb F ++ LA ++ NL ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; left; apply AM.In_lib_arenaA; exact Hb).
      destruct HD as [(b & Hb & Hab)|[(b & Hb & Hab)|[HD|(a' & Ha' & ->)]]].
      - pose proof (BLK b a (INL b Hb) Hab). lia.
      - pose proof (BLK b a (INA b Hb) Hab). lia.
      - unfold A_DSLC_LO, A_DSLC_HI in HD. lia.
      - assert (A'0 : 0 <= a' < ATOP).
        { destruct Ha' as [(b & Hb & Hab)|(b & Hb & Hab)];
            [pose proof (AM.blkA_range AI _ _ _ F LA (NL ++ LBL) m' b HP' (INL b Hb)) as (BK & _ & BT)
            |pose proof (AM.blkA_range AI _ _ _ F LA (NL ++ LBL) m' b HP' (INA b Hb)) as (BK & _ & BT)];
            unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK; lia. }
        rewrite AM.shadow_of_div in Hr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Hr.
        clear - Hr A'0 FBK' FSr L0 L2 AH. Z.div_mod_to_equations. lia. }
    assert (LRh : LIB mh d' (pws c) LA (NL ++ LBL)).
    { apply (LRF m' mh d' (pws c) LA (NL ++ LBL) LR'); [| exact ARB].
      intros a Ha HD. pose proof (NDOM a Ha HD) as NIN.
      assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; exact NIN).
      split; [exact (EOUT _ OUT)|]. intros W1. rewrite (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact W1. }
    (* the call's frame up to the hybrid *)
    assert (ZPh : forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA LBL) sp a -> ~ X a ->
              mh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
              /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs mh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha HC HX. destruct (Z_le_gt_dec l a) as [X1|X1]; [destruct (Z_lt_ge_dec a h) as [X2|X2]|].
      - assert (IN : l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h)
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        split; [exact (EIN _ IN)|]. intros W1. rewrite (WVE mh m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EIN _ IN)). exact W1.
      - assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)).
      - assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    assert (MOh : AM.MemInvAo LIB hp AI glob_shzA F RNG' d' s' mh c LA (NL ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.minvc_close_callLA LIB hp AI glob_shzA).
      all: first [ exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                 | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                 | exact AOKs | exact MO | exact SPL | exact SPS | exact FPLE | exact ZPh | exact XOK | exact HPh | exact SOE
                 | exact AEFh | exact MIh | exact RTh | exact STh | exact REL' | exact WF' | exact EAR | exact ET | exact EP
                 | exact EC | exact LRh | idtac ]. }
    assert (PRh : presFA AI F (winVA F) m mh)
      by exact (presF_callA24 F RNG RNG' s s' LA LBL NL sp m mh X AOKs HP HPh SPL SPS ZPh XB).
    assert (FW : BA.bandA F [(l, h)]) by (constructor; [left; cbn [fst snd]; lia| constructor]).
    pose proof (BA.minvo_bandA LIB hp AI glob_shzA LRF GSF F RNG' d' s' mh m' c LA (NL ++ LBL) errv _ MOh AOKs MUh' WMh' FW MI')
      as MO'.
    pose proof (presFA_band24 F RNG' s' LA (NL ++ LBL) mh mh m' _ HPh AOKs MUh' WMh' FW
                  ltac:(constructor; [cbn [fst snd]; exact LU| constructor])) as PR'.
    split; [exact MO'|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [| exact PR'].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PRh].
    intros x X0. left. exact X0.
  Qed.

  (** close_callA24 at a librep parameter over st .. c, the redzone between them kept (11-15 close_callF24's
      [F' + 256, F' + 448],    ) *)
  Lemma close_callA24w : forall (lr : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA lr ->
    forall F RNG RNG' (d d' : DS) s s' (m m' : word -> option byte) c LA LBL NL errv sp (X : Z -> Prop) l h,
    actx_okA F -> AM.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    ac_fr F + 32 <= l -> l < h -> h <= ac_fr F + 480 -> l = ac_fr F + 256 -> h = ac_fr F + 448 ->
    (forall x : word, ac_fr F + 368 <= bv_unsigned x < ac_fr F + 400 -> m' x = m x) ->
    (forall x : word, l <= bv_unsigned x < h -> m x <> None /\ m' x <> None) ->
    (forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA LBL) sp a -> ~ X a -> ~ (l <= a < h) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.call_X_okLA LA LBL X ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
    AHEAPa (ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (AM.LBa F LA (NL ++ LBL)) m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s ->
    VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d' c -> VmRepA.vm_wf d' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d ->
    lr m' d' (pws c) LA (NL ++ LBL) -> AM.arena_blocks_ofA d' LA ->
    AM.MemInvAo lr hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv
    /\ presFA AI F (winA24 F) m m'.
  Proof.
    intros lr LRFg F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X l h AOK MO SPL SPS FPLE L0 L1 L2 El Eh RZK MPH ZP XOK XB
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC LR' ARB.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (BA.frA_facts F AOKs) as (cf & INFr & FSr & FBr & F8r).
    assert (FBK' := FBr). unfold AB.ablk, AB.KLS, AB.AIMG_HI in FBK'.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0 & _).
    fold (AM.LBa F LA LBL) in HP.
    (* the hybrid: [l, h) as at m, the rest as at m' *)
    set (mh := fun x : word => if ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool then m x else m' x).
    assert (EIN : forall x : word, l <= bv_unsigned x < h -> mh x = m x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with true; [reflexivity|].
      symmetry. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
    assert (EOUT : forall x : word, ~ (l <= bv_unsigned x < h) -> mh x = m' x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with false; [reflexivity|].
      symmetry. apply andb_false_iff.
      destruct (Z_le_gt_dec l (bv_unsigned x)); [right; apply Z.ltb_ge; lia| left; apply Z.leb_gt; lia]. }
    assert (WVS : forall (mm : word -> option byte) x, mm x <> None -> wview psegs mm x <> None).
    { intros mm x Hx. unfold wview. destruct (mm x) eqn:E; [discriminate| contradiction]. }
    assert (WVE : forall (m1 m2 : word -> option byte) x, m1 x = m2 x -> wview psegs m1 x = wview psegs m2 x)
      by (intros m1 m2 x E; unfold wview; rewrite E; reflexivity).
    assert (MUh : munch [(l, h)] m' mh) by (intros x Hx; cbn [outside] in Hx; apply EOUT; lia).
    assert (MUh' : munch [(l, h)] mh m') by (intros x Hx; cbn [outside] in Hx; symmetry; apply EOUT; lia).
    assert (WMh : wmono psegs m' mh).
    { intros x Hx. destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1];
        [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - rewrite (WVE mh m x (EIN x ltac:(lia))). apply WVS. exact (proj1 (MPH x ltac:(lia))).
      - rewrite (WVE mh m' x (EOUT x ltac:(lia))). exact Hx.
      - rewrite (WVE mh m' x (EOUT x ltac:(lia))). exact Hx. }
    assert (WMh' : wmono psegs mh m').
    { intros x Hx. destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1];
        [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - apply WVS. exact (proj2 (MPH x ltac:(lia))).
      - rewrite <- (WVE mh m' x (EOUT x ltac:(lia))). exact Hx.
      - rewrite <- (WVE mh m' x (EOUT x ltac:(lia))). exact Hx. }
    assert (MIh : mem_inv psegs mh).
    { intros x b Hx. unfold mh in Hx.
      destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool; [exact (MI0 x b Hx)| exact (MI' x b Hx)]. }
    assert (HPh : AHEAPa (ac_L F) RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (AM.LBa F LA (NL ++ LBL)) mh).
    { apply (AMI.AI_frame AI _ _ _ _ m' mh [(l, h)] HP' MUh WMh).
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left.
      exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)).
      split; [apply AM.In_LBa_fk; exact INFr|]. cbn [AB.ab_addr AB.ab_size]. lia. }
    assert (AEFh : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT mh d').
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_lib.aef_cells_munchA [(l, h)] m' mh d');
        [exact AEF'| exact MUh| exact WMh|].
      intros X0 n0 HX. cbn [disjoint_from]. split; [| exact I]. unfold PAEF_BLOCK, PAEF_EXT in HX. lia. }
    assert (RTh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mh).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch [(l, h)] m' mh);
        [exact RT'| exact MUh| exact WMh|]. intros x Hx. cbn [outside]. split; [lia| exact I]. }
    assert (STh : stk psegs mh (ac_lo F) sp).
    { eapply stk_transport_disjoint; [exact ST'| exact MUh| exact WMh|]. cbn [disjoint_from]. split; [| exact I].
      unfold ARM_STACK_A in *. lia. }
    (* the library's domain misses [l, h): the frame is apart from every heap block; DSLC is image; shadows lie in the
       shadow region *)
    assert (NDOM : forall a, 0 <= a < 2^64 ->
              (in_ablk3 (NL ++ LBL) a \/ in_ablk3 (AM.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
               \/ (exists a', (in_ablk3 (NL ++ LBL) a' \/ in_ablk3 (AM.lib_arenaA LA) a')
                              /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
              ~ (l <= a < h)).
    { intros a Ha HD Hr.
      assert (BLK : forall b a0, In b (ac_lb F ++ LA ++ NL ++ LBL) -> ab3_addr b <= a0 < ab3_addr b + ab3_size b ->
                    a0 < ac_fr F \/ ac_fr F + AF.fk_fsize cf <= a0).
      { intros b a0 Hb Hab.
        assert (INb : In (to_ablock b) (AM.LBa F LA (NL ++ LBL))) by (apply AM.In_LBa_l; exact Hb).
        assert (INf : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)) (AM.LBa F LA (NL ++ LBL)))
          by (apply AM.In_LBa_fk; exact INFr).
        pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP' INb INf ltac:(destruct b as [[??]?]; discriminate)) as DJ.
        destruct b as [[p0 A0] k0]. unfold ab3_addr, ab3_size in Hab. cbn in DJ, Hab. lia. }
      assert (INL : forall b, In b (NL ++ LBL) -> In b (ac_lb F ++ LA ++ NL ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; right; exact Hb).
      assert (INA : forall b, In b (AM.lib_arenaA LA) -> In b (ac_lb F ++ LA ++ NL ++ LBL))
        by (intros b Hb; apply in_or_app; right; apply in_or_app; left; apply AM.In_lib_arenaA; exact Hb).
      destruct HD as [(b & Hb & Hab)|[(b & Hb & Hab)|[HD|(a' & Ha' & ->)]]].
      - pose proof (BLK b a (INL b Hb) Hab). lia.
      - pose proof (BLK b a (INA b Hb) Hab). lia.
      - unfold A_DSLC_LO, A_DSLC_HI in HD. lia.
      - assert (A'0 : 0 <= a' < ATOP).
        { destruct Ha' as [(b & Hb & Hab)|(b & Hb & Hab)];
            [pose proof (AM.blkA_range AI _ _ _ F LA (NL ++ LBL) m' b HP' (INL b Hb)) as (BK & _ & BT)
            |pose proof (AM.blkA_range AI _ _ _ F LA (NL ++ LBL) m' b HP' (INA b Hb)) as (BK & _ & BT)];
            unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK; lia. }
        rewrite AM.shadow_of_div in Hr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Hr.
        clear - Hr A'0 FBK' FSr L0 L2 AH. Z.div_mod_to_equations. lia. }
    assert (LRh : lr mh d' (pws c) LA (NL ++ LBL)).
    { apply (LRFg m' mh d' (pws c) LA (NL ++ LBL) LR'); [| exact ARB].
      intros a Ha HD. pose proof (NDOM a Ha HD) as NIN.
      assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
        by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; exact NIN).
      split; [exact (EOUT _ OUT)|]. intros W1. rewrite (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact W1. }
    (* the call's frame up to the hybrid *)
    assert (ZPh : forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA LBL) sp a -> ~ X a ->
              mh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
              /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs mh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha HC HX. destruct (Z_le_gt_dec l a) as [X1|X1]; [destruct (Z_lt_ge_dec a h) as [X2|X2]|].
      - assert (IN : l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h)
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        split; [exact (EIN _ IN)|]. intros W1. rewrite (WVE mh m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EIN _ IN)). exact W1.
      - assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)).
      - assert (OUT : ~ (l <= bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) < h))
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    assert (MOh : AM.MemInvAo lr hp AI glob_shzA F RNG' d' s' mh c LA (NL ++ LBL) errv).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.minvc_close_callLA_fpk LIB hp AI glob_shzA).
      all: first [ exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                 | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                 | exact AOKs | exact MO | exact SPL | exact SPS | exact FPLE | exact ZPh | exact XOK | exact HPh | exact SOE
                 | exact AEFh | exact MIh | exact RTh | exact STh | exact REL' | exact WF' | exact EAR | exact ET | exact EP
                 | exact EC | exact LRh | idtac ]. }
    assert (PRh : presFA AI F (winVA F) m mh)
      by exact (presF_callA24 F RNG RNG' s s' LA LBL NL sp m mh X AOKs HP HPh SPL SPS ZPh XB).
    assert (FW : BA.bandA F [(l, h)]) by (constructor; [left; cbn [fst snd]; lia| constructor]).
    pose proof (BA.minvo_bandA lr hp AI glob_shzA LRFg GSF F RNG' d' s' mh m' c LA (NL ++ LBL) errv _ MOh AOKs MUh' WMh' FW MI')
      as MO'.
    (* the redzone between st and c is kept: the band write refined to the two runs *)
    assert (MUh2 : munch [(ac_fr F + 256, ac_fr F + 368); (ac_fr F + 400, ac_fr F + 448)] mh m').
    { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
      destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1]; [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - rewrite (EIN x ltac:(lia)). apply RZK. subst l h. lia.
      - symmetry. apply EOUT. lia.
      - symmetry. apply EOUT. lia. }
    assert (FW2 : BA.bandA F [(ac_fr F + 256, ac_fr F + 368); (ac_fr F + 400, ac_fr F + 448)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [left; cbn [fst snd]; lia| constructor]]).
    pose proof (presFA_band24 F RNG' s' LA (NL ++ LBL) mh mh m' _ HPh AOKs MUh2 WMh' FW2
                  ltac:(constructor; [cbn [fst snd]; intros y Hy; left; lia
                                     | constructor; [cbn [fst snd]; intros y Hy; right; left; lia| constructor]])) as PR'.
    split; [exact MO'|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [| exact PR'].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PRh].
    intros x X0. left. exact X0.
  Qed.

  (** a client address of a heap list is one of every larger list (11-15 aclient_incl24,    ) *)
  Lemma aclient_inclA : forall LB LB' sp a, incl LB LB' -> AMI.aclient_addr CI LB sp a -> AMI.aclient_addr CI LB' sp a.
  Proof.
    intros LB LB' sp a INC [H|[H|[(b & Hb & Hr)|(a' & [H|[H|(c & A & n & Hb & Hr)]] & E)]]].
    - left; exact H.
    - right; left; exact H.
    - right; right; left. exists b. split; [apply INC; exact Hb| exact Hr].
    - right; right; right. exists a'. split; [left; exact H| exact E].
    - right; right; right. exists a'. split; [right; left; exact H| exact E].
    - right; right; right. exists a'. split; [right; right; exists c, A, n; split; [apply INC; exact Hb| exact Hr]| exact E].
  Qed.

  (** LIB at the D-state with the window [w] put in (11-15 LIBW24,    ): the one close across inflateBackInit_ ..
      inflateBackEnd runs at the old window (minvc_close_callLA keeps d_t), minvo_setwinA puts the new window in *)
  Definition LIBWA (w : arr) : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => LIB m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d
                                  (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w)) ps LA LBL.

  Lemma lr_frame_LIBWA : forall w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA (LIBWA w).
  Proof. intros w m m' d ps LA LBL H K A. exact (LRF m m' _ ps LA LBL H K A). Qed.

  Lemma minvo_setwinA : forall w F RNG (d : DS) s m c LA LBL errv,
    AM.MemInvAo (LIBWA w) hp AI glob_shzA F RNG d s m c LA LBL errv ->
    AM.MemInvAo LIB hp AI glob_shzA F RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d
                                            (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w)) s m c LA LBL errv.
  Proof.
    intros w F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                                        & SPC & MI & STK & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; cbn; assumption|].
    split; [exact CH|]. split; [exact SCR|]. split; [exact HP|]. split; [exact LR|]. split; [exact AEF|].
    exact (conj SO (conj PAY (conj CFG (conj IB1 (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MI (conj STK (conj AUX
             (conj RT (conj SZS (conj SW (conj SZV (conj GS (conj VH PEN))))))))))))))))).
  Qed.

  (** ZtInvU.ztinv across a new window (11-15 ztinv_set_win24,    ) *)
  Lemma ztinv_set_winA : forall (d : DS) w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d ->
    arr_len w = Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w)).
  Proof.
    intros d w (HF & IB & DG & IH & IV & FT & XL & HR & IC & _ & DH) WL WG.
    split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact IV|].
    split; [exact FT|]. split; [exact XL|]. split; [exact HR|].
    split; [exact IC| split; [split; [exact WL| exact WG]| exact DH]].
  Qed.

  (** no slot's footprint meets sc_win's payload (11-15 win_apart24,    ) *)
  Lemma win_apartA : forall L RNG st F m (d : DS) ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a,
    AHEAPa L RNG st (AM.LBa F LA LBL) m -> LRA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> (i < 16)%nat ->
    LRA.slot_fpA (LRA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (nth i ps 0)
      (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) a ->
    ~ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A).
  Proof.
    intros L RNG st F m d ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a HP LX ELA Hi Ha Hw.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INw : In (p4, A4, 32784) LA) by (rewrite ELA; apply in_or_app; right; left; reflexivity).
    assert (INwL : In (to_ablock (p4, A4, 32784)) (AM.LBa F LA LBL))
      by (apply AM.In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INw).
    pose proof (AM.blkA_range AI _ _ _ F LA LBL m (p4, A4, 32784) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INw)) as (WK & _ & WT).
    unfold ab3_addr, ab3_size in WK, WT. cbn [fst snd] in WK, WT. unfold AB.ablk, AB.KLS, AB.AIMG_HI in WK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in Hw.
    assert (BR : forall bl x, In bl (ac_lb F ++ LA ++ LBL) -> ab3_addr bl <= x < ab3_addr bl + ab3_size bl -> 0 <= x < ATOP).
    { intros bl x Hbl Hx. pose proof (AM.blkA_range AI _ _ _ F LA LBL m bl HP Hbl) as (BK & _ & BT).
      unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK. lia. }
    assert (OTH : forall bl, In bl (ac_lb F ++ LA ++ LBL) -> to_ablock bl <> to_ablock (p4, A4, 32784) ->
                  ab3_addr bl <= a < ab3_addr bl + ab3_size bl -> False).
    { intros [[pb Ab] nb'] Hb NE Hr.
      assert (INb : In (to_ablock (pb, Ab, nb')) (AM.LBa F LA LBL)) by (apply AM.In_LBa_l; exact Hb).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INwL NE) as DJ.
      cbn in DJ. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. lia. }
    assert (PAYB : forall pv n, LRA.in_lib_arenaA LA pv n -> pv <= a < pv + n -> False).
    { intros pv n (pb & Hpb & Epv & Hn) Hr. rewrite ELA, pay_arena_app4A in Hpb.
      apply (OTH pb); [apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; left; exact Hpb| |lia].
      pose proof (lba_LA_nodupA F LA LBL ND) as NDA. rewrite ELA, map_app in NDA.
      exact (nodup_app_apart24 _ _ _ _ NDA (in_map _ _ _ Hpb) (or_introl eq_refl)). }
    assert (PAYS : forall pv n a', LRA.in_lib_arenaA LA pv n -> pv <= a' < pv + n -> 0 <= a' < ATOP).
    { intros pv n a' (pb & Hpb & Epv & Hn) Hr. rewrite ELA, pay_arena_app4A in Hpb.
      apply (BR pb); [apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; left; exact Hpb| lia]. }
    assert (LBK : forall bl, In bl LBL -> ab3_addr bl <= a < ab3_addr bl + ab3_size bl -> False).
    { intros bl Hbl Hr. apply (OTH bl); [apply in_or_app; right; apply in_or_app; right; exact Hbl| |exact Hr].
      intros E. exact (lba_neqA F LA LBL _ _ ND INw Hbl (eq_sym E)). }
    assert (SHD : forall a', 0 <= a' < ATOP -> a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a' -> False).
    { intros a' Ha' ->. rewrite AM.shadow_of_div in Hw. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Hw.
      clear - Ha' Hw WK WT AH. Z.div_mod_to_equations. lia. }
    pose proof LX as (_ & (_ & SLOTS) & _). destruct (SLOTS i Hi) as (_ & _ & SR). unfold LRA.slot_fpA in Ha.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p
                (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))
      as [[bs|bs|z ds|z st']|]; [ | | | | exact Ha].
    - destruct SR as (_ & _ & IA). exact (PAYB _ _ IA Ha).
    - destruct SR as (_ & _ & IA). exact (PAYB _ _ IA Ha).
    - destruct SR as (IA & _).
      destruct Ha as [[Hs|(b & blk & _ & E & Hr)]|(a' & [Hs|(b & blk & _ & E & Hr)] & Ea)].
      + unfold LRA.fp_strmA in Hs. exact (PAYB _ _ IA Hs).
      + exact (LBK blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) Hr).
      + unfold LRA.fp_strmA in Hs. exact (SHD a' (PAYS _ _ _ IA Hs) Ea).
      + refine (SHD a' (BR blk a' _ Hr) Ea).
        apply in_or_app; right; apply in_or_app; right; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E).
    - destruct SR as (IA & _).
      destruct Ha as [[Hs|(b & blk & _ & E & Hr)]|(a' & [Hs|(b & blk & _ & E & Hr)] & Ea)].
      + unfold LRA.fp_strmA in Hs. exact (PAYB _ _ IA Hs).
      + exact (LBK blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E) Hr).
      + unfold LRA.fp_strmA in Hs. exact (SHD a' (PAYS _ _ _ IA Hs) Ea).
      + refine (SHD a' (BR blk a' _ Hr) Ea).
        apply in_or_app; right; apply in_or_app; right; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E).
  Qed.

  (** a new window: the library's representation with zt_win replaced, from the window's cells and a frame of the rest
      of the library's footprint (11-15 lrx_win_updA,    ; TREP_WIN_SET_A / TREP_WIN_TFP_A) *)
  Lemma lrx_win_updA : forall L RNG st F m m' (d : DS) ps LA LBL HA (w : arr) LA0 p4 A4 b3 b2 b1,
    AHEAPa L RNG st (AM.LBa F LA LBL) m -> LRA.librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
    rw_cells psegs m' (A4 + 16) [CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes
                                       (arr_slice w 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))] ->
    LRA.keepsA m m' (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.lib_fpA tfpA d ps LA LBL HA a
                              /\ ~ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)) ->
    arr_len w = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A -> (forall j, 0 <= arr_get w j < 256) ->
    LRA.librepAx srep_defA srep_infA trepA tfpA m'
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w))
      ps LA LBL HA.
  Proof.
    intros L RNG st F m m' d ps LA LBL HA w LA0 p4 A4 b3 b2 b1 HP LX ELA WC KP WL WG.
    pose proof LX as LX0.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (INw : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; left; reflexivity).
    pose proof (AM.blkA_range AI _ _ _ F LA LBL m (p4, A4, 32784) HP INw) as (WK & _ & _).
    unfold ab3_addr, ab3_size in WK. cbn [fst snd] in WK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in WK.
    assert (KS : forall a, LRA.statics_rngA a -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)).
    { intros a Ha. assert (R : 0 <= a < 2^64) by (unfold LRA.statics_rngA in Ha; lia).
      refine (proj1 (KP a R (conj (or_introl Ha) _))). unfold LRA.statics_rngA in Ha.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A. lia. }
    assert (RCK : forall A0 cs, rw_cells psegs m A0 cs ->
                  (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> LRA.statics_rngA a) -> rw_cells psegs m' A0 cs).
    { intros A0 cs RC HR. eapply AH.rw_cells_agreeA; [exact RC|]. intros a Ha. apply KS. apply HR. exact Ha. }
    split; [split|].
    { destruct STA as ((armed & AR & C1) & (w1 & C2) & (w2 & C3) & (w3 & C4) & (w4 & C5)).
      split; [exists armed; split; [exact AR| apply (RCK _ _ C1); intros a Ha; cbn in Ha; unfold LRA.statics_rngA; lia]|].
      split; [exists w1; apply (RCK _ _ C2); intros a Ha; cbn in Ha; unfold LRA.statics_rngA; lia|].
      split; [exists w2; apply (RCK _ _ C3); intros a Ha; cbn in Ha; unfold LRA.statics_rngA; lia|].
      split; [exists w3; apply (RCK _ _ C4); intros a Ha; cbn in Ha; unfold LRA.statics_rngA; lia|].
      exists w4; apply (RCK _ _ C5); intros a Ha; cbn in Ha; unfold LRA.statics_rngA; lia. }
    { unfold LRA.fa_ready1A in *. apply (RCK _ _ FR1). intros a Ha. cbn in Ha. unfold LRA.statics_rngA. lia. }
    split; [split|].
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t].
      apply (TREP_WIN_SET_A m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA LA0 p4 A4 b3 b2 b1 w TR ELA
               ltac:(clear - WK; lia) WL WG WC).
      intros a Ha [Ht Hw]. exact (KP a Ha (conj (or_intror (or_introl Ht)) Hw)). }
    { intros i Hi.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t].
      pose proof (SLOTS i Hi) as SR. unfold LRA.slot_repA in SR |- *.
      destruct SR as (K1 & K2 & SR). split; [exact K1|]. split; [exact K2|].
      assert (KF : forall a, 0 <= a < 2^64 ->
                   LRA.slot_fpA (LRA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (nth i ps 0)
                     (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) a ->
                   m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                   /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                       wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
      { intros a Ha Hs. apply KP; [exact Ha|]. split; [right; right; exists i; split; [exact Hi| exact Hs]|].
        exact (win_apartA L RNG st F m d ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a HP LX0 ELA Hi Hs). }
      unfold LRA.slot_fpA in KF.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p
                  (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))
        as [[bs|bs|z ds|z st']|]; [| | | | exact I].
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia)) as [E _].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite E. reflexivity.
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia)) as [E _].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite E. reflexivity.
      - destruct SR as (IA & SRp). split; [exact IA|]. apply (SDF m m' _ HA _ z ds SRp). intros a Ha Hs. exact (KF a Ha Hs).
      - destruct SR as (IA & SRp). split; [exact IA|]. apply (SIF m m' _ HA _ z st' SRp). intros a Ha Hs. exact (KF a Ha Hs). }
    split; [exact LRL|]. split; [exact PERM|].
    split.
    { intros i a Hi HL Fa Ta. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t] in Ta.
      apply (proj1 (TREP_WIN_TFP_A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w LA HA a)) in Ta.
      exact (SAP i a Hi HL Fa Ta). }
    split; [exact LEN4|]. split; [exact HL16|]. split; [exact PL16|]. split; [exact SWA|].
    split; [exact (ztinv_set_winA d w ZTI ltac:(rewrite WL; reflexivity) WG)|].
    intros i a bs Hi HB Fa Ta. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t] in Ta.
    apply (proj1 (TREP_WIN_TFP_A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) w LA HA a)) in Ta.
    exact (BTA i a bs Hi HB Fa Ta).
  Qed.

  (** the exit at + 0x3590 (both branches): st.i / c.i's shadow back to f8 (W24.au24_x), on into the accounting tail at its
      rc clamp (+ 0x35e4, acct_post_clamp_r2A); acct_preA from the join's facts: the invariant across the band write
      (ArmBandA), the slots and the scratch over winA24 (pscratch_rebuildA), the arm window (presFA_band_closeA) *)
  Lemma exitA24 : forall F RNG RNG' (d d' : DS) (m m' : mem) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (c' : VmCells.vmc) (rcz : Z) jst jc
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    0 <= rcz < 2^64 ->
    pslotsA F m -> pscratchA F m -> presFA AI F (winA24 F) m m' ->
    MemInvAc LIB hp AI glob_shzA F RNG' d' s' m' c' -> fpA F RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    rw_cells psegs m' (ac_fr F + 256) [CB 112 jst] -> rw_cells psegs m' (ac_fr F + 400) [CB 48 jc] ->
    rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open) ->
    mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
      (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
              (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 24) (Z.min rcz 2) d') s' RNG' ms'')
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_sp F))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (ac_fr F + 160)) (wz (Z.of_N 24))
             (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576))
             t3 t4 t5 t6)
          FR (wz W24.AU_IB_POISON) fc None m' (seg_rom psegs)).
  Proof.
    intros F RNG RNG' d d' m m' s' c' rcz jst jc ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc
           AOK S1SP S1TOP NOK NLE NSK RCZ PSL PSC PF MC FP FK ST CC BST MI DI AFR FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (BA.shbA_bounds F AOKs) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8).
    destruct (BA.frA_facts F AOKs) as (cf & INFr & FSr & FBr & F8r).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof FP9 as (SB0 & SBB & _).
    destruct (proj1 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' m' c') MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    eapply (W24.au24_x FR fc (ac_sp F) (V_A F) (ac_fr F) _ RNG' m');
      [ clear - SB0; lia | clear - SBB; lia | exact MI | exact BST
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP9| clear; lia] | ].
    intros m'' MU WM MI'' BSC.
    (* ---- the invariant across the band write ---- *)
    assert (BW : BA.bandA F [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)]).
    { constructor; [right; cbn [fst snd]; lia| constructor]. }
    pose proof (BA.minvo_bandA LIB hp AI glob_shzA LRF GSF F RNG' d' s' m' m'' c' LA LBL errv _ MO AOKs MU WM BW MI'') as MO''.
    (* ---- presFA over winA24 across it: the munch window refined to the two runs it changes ---- *)
    assert (MU2 : munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46);
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50,
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)] m' m'').
    { apply (gap_keepA m' m'' _ W24.ib_sh_open W24.ib_sh_closed BST BSC); [right; reflexivity| left; reflexivity| | | exact MU].
      - clear - SB1. unfold AB.KLS in SB1. lia.
      - clear - SBB. lia. }
    assert (BW2 : BA.bandA F [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46);
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50,
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)]).
    { constructor; [right; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]. }
    pose proof (presFA_band24 F RNG' s' LA LBL m' m' m'' _ HP AOKs MU2 WM BW2
                  ltac:(constructor; [cbn [fst snd]; intros y Hy; right; right; left; lia
                                     | constructor; [cbn [fst snd]; intros y Hy; right; right; right; lia| constructor]])) as P2.
    assert (PF2 : presFA AI F (winA24 F) m m'')
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF| exact P2]).
    (* ---- st and c at m'' (the band write is in the shadow region) ---- *)
    assert (ST2 : rw_cells psegs m'' (ac_fr F + 256) [CB 112 jst]).
    { eapply rw_cells_transport; [exact ST| exact MU| exact WM|].
      cbn [disjoint_from cells_size csize]. split; [| exact I].
      clear - FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia. }
    assert (CC2 : rw_cells psegs m'' (ac_fr F + 400) [CB 48 jc]).
    { eapply rw_cells_transport; [exact CC| exact MU| exact WM|].
      cbn [disjoint_from cells_size csize]. split; [| exact I].
      clear - FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia. }
    (* ---- the accounting tail at its rc clamp ---- *)
    pose proof (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNG' 24%N d d' m m'' s' c' rcz
                  ra t0 t1 t2 s0 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc RCZ) as T.
    unfold arm_regsA in T. rewrite S1SP in T.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [eapply T| intros ms'' H; cbv beta; split; [exact FK| exact H]].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_preA.
    split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|]. split; [exact FP|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [clear - RCZ; lia|]. split; [clear; lia|].
    split; [apply (proj2 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' m'' c')); exists LA, LBL, errv; exact MO''|].
    split.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winA24 F) m m'');
        [exact S1SP| clear - S1SP SB7 SB8; lia| | exact PF2| exact PSL].
      intros a Ha. pose proof (au24_vplA F AOK) as VPL. pose proof (@ATOP_lo rc) as AL.
      unfold winA24, winVA, U24.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
      unfold A_V_SIZE, AB.KLS in *. clear - Ha S1SP SB1 SB2 SB4 SB5 SB6 SB7 VPL AL. lia. }
    split; [exact (pscratch_rebuildA F m m'' jst jc AOK S1SP PF2 PSC ST2 CC2 BSC)|].
    split.
    { apply (BA.presFA_band_closeA AI F m m'' AOKs).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PF2].
      exact (winA24_ArmSh F). }
    split; [exact DI|]. split; [exact AFR| exact FRM].
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c10 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    let kf : bool := (ArmKit25A.flagD d1).1 in
    forall (FV : Z.b2z kf = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (WM6 : wmono psegs m5 m6),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (m7 : mem),
    forall (px : aptrA),
    forall (nx : Z),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 ([(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : LibRepA.bmapA ([(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3) ([(pS, AS, nS)] ++ LBL3) (is_self_blk ist) = Some (pS, AS, nS)),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    forall (m7a : mem),
    forall (WM7a : wmono psegs m7 m7a),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (m7b : mem),
    forall (WM7b : wmono psegs m7a m7b),
    forall (ST7b : rw_cells psegs m7b (ac_fr F + 256) [C8 (wz (if Z.b2z kf =? 1 then A1 + 16 else 0)); C4 (wz (if Z.b2z kf =? 1 then Prelim.zlength inb else 0))]),
    forall (INI7 : In {| BA.AB.ab_kind := AB.ABHeap p1; BA.AB.ab_addr := A1; BA.AB.ab_size := 8208 |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (INW7 : In {| BA.AB.ab_kind := AB.ABHeap p4; BA.AB.ab_addr := A4; BA.AB.ab_size := 32784 |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BIM : AddrAU.seg3_hi <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (ESS : Sst = AS + A_hookStmt.HOOK_HDR_A),
    forall (ESZ : Sst + ZiBackStmtA.ISTATE_SIZE_A <= AS + nS),
    forall (INF7 : In {| BA.AB.ab_kind := AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := AF.fk_fsize cf |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (INS7 : In {| BA.AB.ab_kind := AB.ABHeap pS; BA.AB.ab_addr := AS; BA.AB.ab_size := nS |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (DFW : A4 + 32784 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A4),
    forall (DFS : AS + nS <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= AS),
    forall (DFI : A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1),
    forall (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1),
    forall (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS),
    forall (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS),
    forall (WIH : AddrAU.seg3_hi <= A4 + 16),
    forall (WA16 : A4 mod 16 = 0),
    forall (WBK : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A4 /\ A4 + 32784 <= ATOP),
    forall (WBT : A4 + 32784 <= ATOP),
    forall (IBK : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (IBT : A1 + 8208 <= ATOP),
    forall (SBKs : AddrAU.seg3_hi <= AS /\ AS + nS <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (SN1 : 1 <= nS),
    forall (SBT : AS + nS <= ATOP),
    forall (NIB : 0 <= Prelim.zlength inb <= 8192),
    forall (LTB : Z.of_nat (length (Stdio.to_bytes inb)) = Prelim.zlength inb),
    forall (CCX7b : rw_cells psegs m7b (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (WLEN0 : arr_len (zt_win (DState.d_t d3)) = Z.of_N SC_WIN),
    forall (WLEN : arr_len (zt_win (DState.d_t d3)) = ZiBackStmtA.WIN_A),
    forall (Et5s : DState.d_t d5 = DState.d_t d3),
    forall (FKS : AS + nS <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (FKW : A4 + 32784 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A4),
    forall (FKI : A1 + 8208 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (RCR8 : - 2 ^ 31 <= InfBack.ibr_rc res < 2 ^ 31),
    forall (WLEN8 : arr_len (InfBack.ibr_win res) = ZiBackStmtA.WIN_A),
    forall (RES : res = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))),
    forall (Eb5s : DState.d_blocks d5 = [(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3),
    forall (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist),
    forall (d9 : DS),
    forall (sB9 : ModelA.PStateA),
    forall (m9 : mem),
    forall (ED9 : d9 = DState.sd_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res))) (DState.d_blocks d3)),
    forall (SO9 : ModelA.psa_so sB9 = ModelA.psa_so s7),
    forall (ELR : LRA.lremA (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) ([(pS, AS, nS)] ++ LBL3) = LBL3),
    forall (EBR : ZHooksD.blk_remove (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) = DState.d_blocks d3),
    forall (Eh5s : DState.d_h d5 = DState.d_h d3),
    forall (Ea5s : DState.d_arena d5 = DState.d_arena d3),
    forall (Ep5s : DState.d_prog d5 = DState.d_prog d3),
    forall (Ec5s : DState.d_cfg d5 = DState.d_cfg d3),
    forall (XA6s : 0 <= DState.d_alloc_n d3 < 2 ^ 31),
    forall (ED9' : DState.sd_t (DState.sd_t d9 (DState.d_t d3)) (zt_set_win (DState.d_t (DState.sd_t d9 (DState.d_t d3))) (InfBack.ibr_win res)) = d9),
    forall (OB9 : DState.d_out_bytes d9 + 239 + 239 < 2 ^ 63),
    forall (d10 : DS),
    forall (m10 : mem),
    forall (ED10 : d10 = note_siteA_r2.vnote_dA true (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) d9),
    forall (WM10 : wmono psegs m9 m10),
    forall (OT0 : 0 <= ZArmsGen.ibo_total (InfBack.ibr_outs res) <= IB_OUT_MAX + ZiBackStmtA.WIN_A),
    forall (OC0 : 0 <= ZArmsGen.ibo_calls (InfBack.ibr_outs res) < 2 ^ 63),
    forall (OS0 : ZArmsGen.ibo_stopped (InfBack.ibr_outs res) = 0 \/ ZArmsGen.ibo_stopped (InfBack.ibr_outs res) = 1),
    forall (OH0 : 0 <= ZArmsGen.ibo_h (InfBack.ibr_outs res) < 2 ^ 64),
    forall (LEd0 : DState.d_pc d <= DState.d_fe d),
    forall (LL10 : 1 <= Prelim.zlength (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) <= 239),
    forall (OB10 : DState.d_out_bytes d10 + 239 < 2 ^ 63),
    forall (OTr : 0 <= ZArmsGen.ibo_total (InfBack.ibr_outs res) < 2 ^ 64),
    forall (d11 : DS),
    forall (sB11 : ModelA.PStateA),
    forall (RNG11 : ExecF.footprint),
    forall (pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pp13 pp14 : word),
    forall (FRg11 : bvmap 5 word),
    forall (fc11 : bv 32),
    forall (m11 : mem),
    forall (FRM11 : frm0 fc11),
    forall (ED11 : d11 = note_siteA_r2.vnote_dA true (U_A24_lib.ib_outn_line (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))) d10),
    forall (MC11 : MemInvAc LIB hp AI glob_shzA F RNG11 d11 sB11 m11 (U_vnote.vnote_vmc 1 (U_vnote.vnote_vmc 1 c4 (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) (U_vnote.vnote_emitted c4 (Prelim.zlength (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK)))) (U_A24_lib.ib_outn_line (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))) (U_vnote.vnote_emitted (U_vnote.vnote_vmc 1 c4 (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK) (U_vnote.vnote_emitted c4 (Prelim.zlength (U_A24_lib.ib_wb_line (8 + Z.of_N (AH.choiceDA 8 d).1) (Prelim.zlength inb) (if kf then 1 else 0) (InfBack.ibr_rc res) Z_OK)))) (Prelim.zlength (U_A24_lib.ib_outn_line (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))))))),
    forall (WM11 : wmono psegs m10 m11),
    forall (LL11 : 1 <= Prelim.zlength (U_A24_lib.ib_outn_line (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))) <= 239),
    forall (AFR11 : ArmSpecA.arm_frame d d11),
    forall (DI11 : ArmSpecA.dinv d11),
    forall (FPA11 : fpA F RNG11),
    forall (FU1 : ExecF.rng RNG11 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FK11 : AFpZone.fpk (ac_L F) RNG RNG11),
    forall (MI11 : mem_inv psegs m11),
    forall (PF011 : presFA AI F (winA24 F) m m11),
    forall (jst9 : list byte),
    forall (ST11 : rw_cells psegs m11 (ac_fr F + 256) [CB 112 jst9]),
    forall (jc11 : list byte),
    forall (CC11c : rw_cells psegs m11 (ac_fr F + 400) [CB 48 jc11]),
    forall (BST11 : rw_cells psegs m11 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (SL368b : rw_cells psegs m11 (ac_sp F + 368) [C8 (wz (ac_fr F + 160))]),
    ExecF.evtF psegs RNG11 (fun ms' : machine_state => ExecF.evtF psegs RNG11 (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG11 /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) ((if InfBack.ibr_rc res =? 1 then 0 else 1) `min` 2) d11) sB11 RNG11 ms'') ms') (MS (mkR (wz W24.AU_IB_RET_NOTE2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) pp0 pp1 pp2 s0 (wz (ac_sp F)) pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 (wz (Z.b2z kf)) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (InfBack.ibr_rc res)) (wz (ac_fr F + 400)) (wz (ShadowA.shadow_of (ac_fr F))) (wz (ac_fr F + 256)) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) pp11 pp12 pp13 pp14) FRg11 (wz W24.AU_IB_RET_NOTE2) fc11 None m11 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC PROG0 NOK NLE NSK NB0 d1 d2 ET ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 kf FV WM13 LA3 LBL3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 m4 c4 EH4 EA4 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 IB16 IB26 IB36 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 m7 px nx ED5 AN5 pS AS nS EBS SO7 RCR WS7 WN7 SN7 Sst SAP7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res m7a WM7a ivd ILd IHd m7b WM7b ST7b INI7 INW7 WBN ALEN1 ALEN2 ALEN3 BIM B16 ESS ESZ INF7 INS7 DFW DFS DFI DIW DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI SPU RCR8 WLEN8 RES Eb5s ESB d9 sB9 m9 ED9 SO9 ELR EBR Eh5s Ea5s Ep5s Ec5s XA6s ED9' OB9 d10 m10 ED10 WM10 OT0 OC0 OS0 OH0 LEd0 LL10 OB10 OTr d11 sB11 RNG11 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pp13 pp14 FRg11 fc11 m11 FRM11 ED11 MC11 WM11 LL11 AFR11 DI11 FPA11 FU1 FK11 MI11 PF011 jst9 ST11 jc11 CC11c BST11 SL368b.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x357c: s4 = (rc != Z_STREAM_END) ; s5 = slot 368 ; s8 = 1 ; s6 = s9 (W24.au24_s10) ; the exit (exitA24) ==== *)
    eapply (W24.au24_s10 FRg11 fc11 (ac_sp F) (V_A F) (ac_fr F) _ RNG11 m11
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res)).
    1: exact RCR8.
    1: clear - ALO ALS AL; unfold ARM_STACK_A in *; lia.
    1: clear - AAB AB47; lia.
    1: clear - SB3; lia.
    1: clear - SB4 AH; lia.
    1: exact MI11.
    1: exact SL368b.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FU1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply (exitA24 F RNG RNG11 d d11 m m11 sB11 _ (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res =? 1 then 0 else 1)
              jst9 jc11).
    1: exact AOK.
    1: exact S1SP.
    1: exact S1TOP.
    1: exact NOK.
    1: exact NLE.
    1: exact NSK.
    1: destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res =? 1); clear; lia.
    1: exact PSL.
    1: exact PSC.
    1: exact PF011.
    1: exact MC11.
    1: exact FPA11.
    1: exact FK11.
    1: exact ST11.
    1: exact CC11c.
    1: exact BST11.
    1: exact MI11.
    1: exact DI11.
    1: exact AFR11.
    1: exact FRM11.
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c09 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    let kf : bool := (ArmKit25A.flagD d1).1 in
    forall (FV : Z.b2z kf = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (WM6 : wmono psegs m5 m6),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (m7 : mem),
    forall (px : aptrA),
    forall (nx : Z),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 ([(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : LibRepA.bmapA ([(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3) ([(pS, AS, nS)] ++ LBL3) (is_self_blk ist) = Some (pS, AS, nS)),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    forall (m7a : mem),
    forall (WM7a : wmono psegs m7 m7a),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (m7b : mem),
    forall (WM7b : wmono psegs m7a m7b),
    forall (ST7b : rw_cells psegs m7b (ac_fr F + 256) [C8 (wz (if Z.b2z kf =? 1 then A1 + 16 else 0)); C4 (wz (if Z.b2z kf =? 1 then Prelim.zlength inb else 0))]),
    forall (INI7 : In {| BA.AB.ab_kind := AB.ABHeap p1; BA.AB.ab_addr := A1; BA.AB.ab_size := 8208 |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (INW7 : In {| BA.AB.ab_kind := AB.ABHeap p4; BA.AB.ab_addr := A4; BA.AB.ab_size := 32784 |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BIM : AddrAU.seg3_hi <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (ESS : Sst = AS + A_hookStmt.HOOK_HDR_A),
    forall (ESZ : Sst + ZiBackStmtA.ISTATE_SIZE_A <= AS + nS),
    forall (INF7 : In {| BA.AB.ab_kind := AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := AF.fk_fsize cf |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (INS7 : In {| BA.AB.ab_kind := AB.ABHeap pS; BA.AB.ab_addr := AS; BA.AB.ab_size := nS |} (map to_ablock (ac_lb F ++ LA3 ++ [(pS, AS, nS)] ++ LBL3) ++ ac_fk F)),
    forall (DFW : A4 + 32784 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A4),
    forall (DFS : AS + nS <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= AS),
    forall (DFI : A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1),
    forall (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1),
    forall (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS),
    forall (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS),
    forall (WIH : AddrAU.seg3_hi <= A4 + 16),
    forall (WA16 : A4 mod 16 = 0),
    forall (WBK : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A4 /\ A4 + 32784 <= ATOP),
    forall (WBT : A4 + 32784 <= ATOP),
    forall (IBK : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (IBT : A1 + 8208 <= ATOP),
    forall (SBKs : AddrAU.seg3_hi <= AS /\ AS + nS <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (SN1 : 1 <= nS),
    forall (SBT : AS + nS <= ATOP),
    forall (NIB : 0 <= Prelim.zlength inb <= 8192),
    forall (LTB : Z.of_nat (length (Stdio.to_bytes inb)) = Prelim.zlength inb),
    forall (CCX7b : rw_cells psegs m7b (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (WLEN0 : arr_len (zt_win (DState.d_t d3)) = Z.of_N SC_WIN),
    forall (WLEN : arr_len (zt_win (DState.d_t d3)) = ZiBackStmtA.WIN_A),
    forall (Et5s : DState.d_t d5 = DState.d_t d3),
    forall (FKS : AS + nS <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (FKW : A4 + 32784 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A4),
    forall (FKI : A1 + 8208 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (m8 : mem),
    forall (j1b j2b : list byte),
    forall (RCR8 : - 2 ^ 31 <= InfBack.ibr_rc res < 2 ^ 31),
    forall (ZS8 : rw_cells psegs m8 (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA j1b Sst j2b)),
    forall (CC8 : rw_cells psegs m8 (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0))),
    forall (OUT8 : ZiBackStmtA.ibout_rngA (InfBack.ibr_outs res)),
    forall (WLEN8 : arr_len (InfBack.ibr_win res) = ZiBackStmtA.WIN_A),
    forall (RES : res = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))),
    forall (Eb5s : DState.d_blocks d5 = [(is_self_blk ist, (px, nx))] ++ DState.d_blocks d3),
    forall (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist),
    forall (zz : zstrm),
    forall (d9 : DS),
    forall (sB9 : ModelA.PStateA),
    forall (RNG9 : ExecF.footprint),
    forall (FK79 : AFpZone.fpk (ac_L F) RNG7 RNG9),
    forall (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 : word),
    forall (FRg9 : bvmap 5 word),
    forall (fc9 : bv 32),
    forall (m9 : mem),
    forall (FRM9 : frm0 fc9),
    forall (ED9 : d9 = DState.sd_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res))) (DState.d_blocks d3)),
    forall (SO9 : ModelA.psa_so sB9 = ModelA.psa_so s7),
    forall (ZP9 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ ac_fr F + 256 + 56 <= a < ac_fr F + 256 + 64 -> m9 (wa a) = m8 (wa a) /\ (wview psegs m8 (wa a) <> None -> wview psegs m9 (wa a) <> None)),
    forall (PV9 : rw_cells psegs m9 (ac_fr F + 256 + 56) [C8 (wz 0)]),
    forall (ELR : LRA.lremA (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) ([(pS, AS, nS)] ++ LBL3) = LBL3),
    forall (EBR : ZHooksD.blk_remove (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) = DState.d_blocks d3),
    forall (ZP79 : forall a : Z, 0 <= a < 2 ^ 64 -> AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) a -> ~ A4 + 16 <= a < A4 + 16 + ZiBackStmtA.WIN_A -> ~ ac_fr F + 256 <= a < ac_fr F + 368 -> ~ ac_fr F + 400 <= a < ac_fr F + 448 -> m9 (wa a) = m7 (wa a) /\ (wview psegs m7 (wa a) <> None -> wview psegs m9 (wa a) <> None)),
    forall (CLFr : forall x : Z, ac_fr F + 256 <= x < ac_fr F + 448 -> AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) x),
    forall (Eh5s : DState.d_h d5 = DState.d_h d3),
    forall (Ea5s : DState.d_arena d5 = DState.d_arena d3),
    forall (Ep5s : DState.d_prog d5 = DState.d_prog d3),
    forall (Ec5s : DState.d_cfg d5 = DState.d_cfg d3),
    forall (XA6s : 0 <= DState.d_alloc_n d3 < 2 ^ 31),
    forall (PF69c : presFA AI F (winA24 F) m6 m9),
    forall (ED9' : DState.sd_t (DState.sd_t d9 (DState.d_t d3)) (zt_set_win (DState.d_t (DState.sd_t d9 (DState.d_t d3))) (InfBack.ibr_win res)) = d9),
    forall (MC9 : MemInvAc LIB hp AI glob_shzA F RNG9 d9 sB9 m9 c4),
    forall (FPA9 : fpA F RNG9),
    forall (OB9 : DState.d_out_bytes d9 + 239 + 239 < 2 ^ 63),
    forall (KFR : forall b : bool, - 2 ^ 31 <= (if b then 1 else 0) < 2 ^ 31),
    ImplA.implMDA RNG9 (DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ Z_OK ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR))) (zz, Z_OK, d9).2) sB9 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms') (MS (mkR (wz W24.AU_IB_RET_END) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) h0 h1 h2 s0 (wz (ac_sp F)) (wz Z_OK) h3 h4 h5 h6 h7 h8 h9 (wz (Z.b2z kf)) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (InfBack.ibr_rc res)) (wz (ac_fr F + 400)) (wz (ShadowA.shadow_of (ac_fr F))) (wz (ac_fr F + 256)) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) h10 h11 h12 h13) FRg9 (wz W24.AU_IB_RET_END) fc9 None m9 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC DI PROG0 NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 kf FV WM13 LA3 LBL3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 PF06 IB16 IB26 IB36 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 RNG7 LE7 m7 px nx ED5 AN5 pS AS nS EBS SO7 RCR WS7 WN7 SN7 Sst SAP7 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res m7a WM7a ivd ILd IHd m7b WM7b ST7b INI7 INW7 WBN ALEN1 ALEN2 ALEN3 BIM B16 ESS ESZ INF7 INS7 DFW DFS DFI DIW DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI SPU m8 j1b j2b RCR8 ZS8 CC8 OUT8 WLEN8 RES Eb5s ESB zz d9 sB9 RNG9 FK79 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 FRg9 fc9 m9 FRM9 ED9 SO9 ZP9 PV9 ELR EBR ZP79 CLFr Eh5s Ea5s Ep5s Ec5s XA6s PF69c ED9' MC9 FPA9 OB9 KFR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x3538: dsl_note(V, "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n", ..) (W24.au24_s8, note_siteA_r2) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W24.au24_s8 FRg9 fc9 (ac_sp F) (V_A F) (ac_fr F) _ RNG9 m9).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG9 d9 sB9 m9 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_wb
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_wb_line (8 + Z.of_N (fst (AH.choiceDA 8 d)))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) (if kf then 1 else 0)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res) Z_OK)
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (8 + Z.of_N (fst (AH.choiceDA 8 d)));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (if kf then 1 else 0);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i Z_OK]
                W24.AU_FMT_IB_WB (ac_sp F) []).
      1: exact AOKs.
      1: exact FPA9.
      1: exact MC9.
      1: exact SMF0.
      1: exact SMF3.
      1: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear; lia.
      1: clear - A32; Z.div_mod_to_equations; lia.
      1: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
         clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia.
      1: vm_compute; reflexivity.
      1: { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
           rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
           rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_lib.mod64_mod32CT.
           split; [split; [clear - WB8; lia| reflexivity]|].
           split; [split; [clear - NIB; lia|
                           unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_small by (clear - NIB; lia); reflexivity]|].
           split; [split; [exact (KFR kf)| reflexivity]|].
           split; [split; [exact RCR8| reflexivity]|].
           split; [split; [unfold Z_OK; lia| reflexivity]| exact I]. }
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_wb_line, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.nl;
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines_IB.zline_ib_wb;
         [clear - WB8; lia| clear - NIB; lia| destruct kf; lia| exact RCR8| unfold Z_OK; lia].
      1: vm_compute; reflexivity.
      1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_wb_line_len.
      1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_wb_line_bytes.
      1: clear - OB9; lia.
      1: exact FRM9. }
    cbv beta. intros [un10 d10] sB10 RNG10 ms10 [FK910 PO10].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO10.
    destruct PO10 as (nn0 & nn1 & nn2 & nn3 & nn4 & nn5 & nn6 & nn7 & nn8 & nn9 & nn10 & nn11 & nn12 & nn13 & nn14 & FRg10 & fc10 & m10
                      & -> & FRM10 & ED10 & MC10 & PF910 & MU10 & WM10 & KS10).
    cbn [snd] in ED10, MC10.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_NOTE1)
      by (clear; unfold W24.AU_IB_RET_NOTE1; cbn; lia).
    assert (FPA10 : fpA F RNG10)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG9 RNG10 RNG10 d10 sB10 m10 _
                  AOKs MC10 FK910 FPA9).
    pose proof FPA10 as (FT1 & FT2 & FT3 & FT4 & FT5 & FT6 & FT7 & FT8 & FT9).
    destruct (proj1 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG10 d10 sB10 m10 _) MC10) as (LA10 & LBL10 & errv10 & MO10).
    pose proof MO10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI10 & _).
    (* ---- c's ctx at m10: inflateBack's post (m8), kept by inflateBackEnd and the note ---- *)
    assert (CSC : forall inp ic oc pad,
              Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA inp ic oc pad)) = 48)
      by (intros; reflexivity).
    assert (CC9 : rw_cells psegs m9 (ac_fr F + 400)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA (A1 + 16)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_ins res)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res) (wz 0))).
    { eapply AH.rw_cells_agreeA; [exact CC8|]. intros a Ha. rewrite CSC in Ha.
      assert (Ha' : ac_fr F + 256 <= a < ac_fr F + 448) by (clear - Ha; lia).
      refine (proj1 (ZP9 a _ (CLFr a Ha') _)); [clear - Ha SB3 SB4 AH; lia| clear - Ha; lia]. }
    assert (NWV : forall x, ac_fr F + 256 <= x < ac_fr F + 448 -> ~ winVA F x)
      by (intros x Hx; unfold winVA, V_A, A_V_OFF; clear - Hx; lia).
    assert (CC10 : rw_cells psegs m10 (ac_fr F + 400)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA (A1 + 16)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_ins res)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res) (wz 0))).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF910| |exact CC9].
      intros a Ha. rewrite CSC in Ha.
      right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
      split; [clear - Ha FSr; lia| apply NWV; clear - Ha; lia]. }
    pose proof OUT8 as (OT0 & OC0 & OS0 & OH0).
    (* ==== + 0x355c: c's total / calls / stopped / h -> dsl_note(V, "  outn=..", ..) (W24.au24_s9, note_siteA_r2) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W24.au24_s9 FRg10 fc10 (ac_sp F) (V_A F) (ac_fr F) _ RNG10 m10
              (ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
              (ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
              (ZArmsGen.ibo_stopped (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
              (ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res)) _ _ _ _).
    1: clear - OS0; lia.
    1: clear - SB3; lia.
    1: clear - SB4 AH; lia.
    1: exact MI10.
    1: exact CC10.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FT8| clear; lia].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the D-state frame d -> d10 (ArmKit25A.mf): the read, the flag, stage, the init's tick, zput + inflateBackEnd, note 1 ---- *)
    assert (LEd0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_cur _
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)) as (_ & LEc & _); exact LEc).
    assert (MF01s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d d1)
      by (rewrite ED1; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf _ _
                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep d) LEd0)).
    assert (MF12s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d1 d2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_mf d1
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF01s)).
    pose proof (mf_of_mfA _ _ _ MF3) as MF23s.
    assert (MF35s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d3 d5).
    { rewrite ED5. apply mf_alloc_stepbA;
        [clear - AN5; lia| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF23s)]. }
    assert (MF59 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d5 d9)
      by (rewrite ED9; apply mf_tbA; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF35s)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_wb_line_len (8 + Z.of_N (fst (AH.choiceDA 8 d)))
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) (if kf then 1 else 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res) Z_OK) as LL10.
    assert (MF910 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d9 d10).
    { rewrite ED10, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf;
        [clear - LL10; lia| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF59)]. }
    assert (OB10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d10 + 239 < 2^63)
      by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF910) as XO; clear - XO OB9; lia).
    assert (OTr : 0 <= ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res) < 2^64)
      by (clear - OT0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in OT0; lia).
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG10 d10 sB10 m10 _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_outn
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_outn_line
                   (ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                   (ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                   (ZArmsGen.ibo_stopped (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                   (ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res)))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu
                   (ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu
                   (ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i
                   (ZArmsGen.ibo_stopped (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu
                   (ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))]
                W24.AU_FMT_IB_OUTN (ac_sp F) []).
      1: exact AOKs.
      1: exact FPA10.
      1: exact MC10.
      1: exact SMF0.
      1: exact SMF3.
      1: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear; lia.
      1: clear - A32; Z.div_mod_to_equations; lia.
      1: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
         clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia.
      1: vm_compute; reflexivity.
      1: { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
           rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
           rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_lib.mod64_mod32CT.
           split; [split; [clear - OTr; lia|
                           unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_small by (clear - OTr; lia); reflexivity]|].
           split; [split; [clear - OC0; lia|
                           unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_small by (clear - OC0; lia); reflexivity]|].
           split; [split; [clear - OS0; lia| reflexivity]|].
           split; [split; [clear - OH0; lia|
                           unfold bv_wrap; change (bv_modulus 64) with (2^64); rewrite Z.mod_small by (clear - OH0; lia); reflexivity]
                  | exact I]. }
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_outn_line, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.nl;
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines_IB.zline_ib_outn;
         [clear - OTr; lia| clear - OC0; lia| clear - OS0; lia| clear - OH0; lia].
      1: vm_compute; reflexivity.
      1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_outn_line_len.
      1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_outn_line_bytes.
      1: exact OB10.
      1: exact FRM10. }
    cbv beta. intros [un11 d11] sB11 RNG11 ms11 [FK1011 PO11].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO11.
    destruct PO11 as (pp0 & pp1 & pp2 & pp3 & pp4 & pp5 & pp6 & pp7 & pp8 & pp9 & pp10 & pp11 & pp12 & pp13 & pp14 & FRg11 & fc11 & m11
                      & -> & FRM11 & ED11 & MC11 & PF1011 & MU11 & WM11 & KS11).
    cbn [snd] in ED11, MC11.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_NOTE2)
      by (clear; unfold W24.AU_IB_RET_NOTE2; cbn; lia).
    (* ==== ret (rc = Z_STREAM_END ? DSL_OK : DSL_LIBERR) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. cbv beta. cbn [fst snd].
    replace (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)
      with (Z.min (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res =? 1 then 0 else 1) 2)
      by (change Z_STREAM_END with 1; destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res =? 1); reflexivity).
    (* ---- the D-state at the exit: note 2 (d10 -> d11); arm_frame d d11, dinv d11 ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_outn_line_len
                  (ZArmsGen.ibo_total (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                  (ZArmsGen.ibo_calls (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                  (ZArmsGen.ibo_stopped (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))
                  (ZArmsGen.ibo_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res))) as LL11.
    assert (MF1011 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d10 d11).
    { rewrite ED11, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf;
        [clear - LL11; lia| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF910)]. }
    assert (AFR11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d11).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame 3);
        [| clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
      change 3 with (0 + (0 + (0 + (1 + (0 + (1 + 1)))))).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d1; [exact MF01s| | clear; lia| clear; lia].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d2; [exact MF12s| | clear; lia| clear; lia].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d3; [exact MF23s| | clear; lia| clear; lia].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d5; [exact MF35s| | clear; lia| clear; lia].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d9; [exact MF59| | clear; lia| clear; lia].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d10; [exact MF910| exact MF1011| clear; lia| clear; lia]. }
    assert (DI9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d9).
    { rewrite ED9, ED5. destruct DI3 as [DWq DLq DArq DH0q DHBq [DFIq DNDq]]. constructor; cbn; try assumption.
      - destruct DWq; constructor; cbn; try assumption.
        clear - EN3 EN2 EN1 RMA AN5 XA6s. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia.
      - split; [| exact DNDq]. eapply Forall_impl; [| exact DFIq]. cbn. intros x Hx. clear - Hx AN5. lia. }
    assert (DI11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d11).
    { rewrite ED11, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv;
        [clear - LL11; lia| exact OB10|].
      rewrite ED10, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv;
        [clear - LL10; lia| clear - OB9; lia| exact DI9]. }
    (* ---- the footprint, the invariant at m11 ---- *)
    assert (FPA11 : fpA F RNG11)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG10 RNG11 RNG11 d11 sB11 m11 _
                  AOKs MC11 FK1011 FPA10).
    pose proof FPA11 as (FU1 & _).
    assert (FK11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG11)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE4
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE7
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK79
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FK910 FK1011)))).
    destruct (proj1 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG11 d11 sB11 m11 _) MC11) as (LA11 & LBL11 & errv11 & MO11).
    pose proof MO11 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI11 & _).
    (* ---- the frame m -> m11: m -> m6 -> m9 over winA24 (the one close), m9 -> m11 over V's window (the two notes) ---- *)
    assert (PF911 : presFA AI F (winVA F) m9 m11)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF910| exact PF1011]).
    assert (PF011 : presFA AI F (winA24 F) m m11).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF06|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF69c|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PF911].
      intros x X. left. exact X. }
    (* ---- st at m9: inflateBack's z_stream (m8), its state pointer cleared by inflateBackEnd (PV9), the rest kept (ZP9) ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.zstrm_back_cellsA in ZS8.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 _ [CB 56 j1b] _) ZS8)) as ZSa.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 _ [CB 56 j1b] _) ZS8)) as ZSr.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 _ [_] _) ZSr)) as ZSb.
    clear ZSr.
    match type of ZSb with rw_cells _ _ ?a _ => replace a with (ac_fr F + 320) in ZSb by (cbn; lia) end.
    match type of ZSb with rw_cells _ _ _ ?cs =>
      assert (ZS9 : rw_cells psegs m9 (ac_fr F + 256) ([CB 56 j1b] ++ [C8 (wz 0)] ++ cs)) end.
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m9 _ _ _)). split.
      - eapply AH.rw_cells_agreeA; [exact ZSa|]. intros a Ha. cbn [cells_size csize] in Ha.
        assert (Ha' : ac_fr F + 256 <= a < ac_fr F + 448) by (clear - Ha; lia).
        refine (proj1 (ZP9 a _ (CLFr a Ha') _)); [clear - Ha' SB3 SB4 AH; lia| clear - Ha; lia].
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m9 _ _ _)). split.
        + match goal with |- rw_cells _ _ ?a _ => replace a with (ac_fr F + 256 + 56) by (cbn; lia) end. exact PV9.
        + match goal with |- rw_cells _ _ ?a _ => replace a with (ac_fr F + 320) by (cbn; lia) end.
          eapply AH.rw_cells_agreeA; [exact ZSb|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          assert (Ha' : ac_fr F + 256 <= a < ac_fr F + 448) by (clear - Ha; lia).
          refine (proj1 (ZP9 a _ (CLFr a Ha') _)); [clear - Ha' SB3 SB4 AH; lia| clear - Ha; lia]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m9 _ _ ZS9) as (jst9 & ST9c).
    match type of ST9c with rw_cells _ _ _ [CB ?n _] => replace n with 112%nat in ST9c by reflexivity end.
    assert (ST11 : rw_cells psegs m11 (ac_fr F + 256) [CB 112 jst9]).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF911| |exact ST9c].
      intros a Ha. cbn [cells_size csize] in Ha.
      right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
      split; [clear - Ha FSr; lia| apply NWV; clear - Ha; lia]. }
    (* ---- c at m11 (CC10, the second note outside it) ---- *)
    assert (CC11 : rw_cells psegs m11 (ac_fr F + 400)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA (A1 + 16)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_ins res)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_outs res) (wz 0))).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF1011| |exact CC10].
      intros a Ha. rewrite CSC in Ha.
      right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
      split; [clear - Ha FSr; lia| apply NWV; clear - Ha; lia]. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m11 _ _ CC11) as (jc11 & CC11c).
    match type of CC11c with rw_cells _ _ _ [CB ?n _] => replace n with 48%nat in CC11c by reflexivity end.
    (* ---- the band's open shadow: m7 -> m9 (ZP79: shadow of fake-frame bytes), m9 -> m11 (presFA over V's window) ---- *)
    assert (BST9 : rw_cells psegs m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
    { eapply AH.rw_cells_agreeA; [exact BST7|].
      change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24. intros x Hx.
      rewrite AM.shadow_of_div in Hx.
      assert (XR : ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 32 <= x
                   < ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 56) by (clear - Hx; lia).
      clear Hx.
      refine (proj1 (ZP79 x _ _ _ _ _)).
      - clear - XR SB3 SB4 AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia.
      - right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)). split.
        + right; right. exists cf, (ac_fr F), (AF.fk_fsize cf). split; [apply AM.In_LBa_fk; exact INFr|].
          clear - XR FSr FR8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; clear - XR; lia).
          change (2 ^ 3) with 8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. clear - XR.
          Z.div_mod_to_equations. lia.
      - intros Hw. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in Hw. clear - Hw XR WBK SB1 SB2 FR0.
        rewrite AM.shadow_of_div in SB1, SB2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        Z.div_mod_to_equations. lia.
      - intros Hs. clear - Hs XR FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI in *. rewrite AM.shadow_of_div in SB1, SB2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        Z.div_mod_to_equations. lia.
      - intros Hc. clear - Hc XR FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI in *. rewrite AM.shadow_of_div in SB1, SB2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        Z.div_mod_to_equations. lia. }
    assert (BST11 : rw_cells psegs m11 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF911| |exact BST9].
      intros a Ha. change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24 in Ha.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F (winVA F) _ (ac_fr F + 256) 192 a INFr);
        cbn [AB.ab_addr AB.ab_size];
        [ clear; lia | clear - FSr; lia | clear - F8r; Z.div_mod_to_equations; lia | clear; lia | clear - SB3; lia
        | intros x Hx; apply NWV; clear - Hx; lia |].
      rewrite AM.nshz_val by (clear - SB3; lia). rewrite !AM.shadow_of_div in Ha |- *. clear - Ha F8r. Z.div_mod_to_equations. lia. }
    (* ---- slot 368 (fr + 160) at m11: the slots are outside the arm window ---- *)
    assert (PSL11 : pslotsA F m11).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.pslotsA_presFA AI F (winA24 F) m m11);
        [exact S1SP| clear - S1SP SB7 SB8; lia| | exact PF011| exact PSL].
      intros a Ha.
      clear - Ha S1SP SB1 SB2 SB4 SB5 SB6 SB7 VPL AL. unfold winA24, winVA, U24.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, A_V_SIZE, AB.KLS in *. lia. }
    destruct (au24_slotsA F m11 PSL11) as (_ & _ & _ & _ & SL368b & _). rewrite S1SP in SL368b.
    exact (inf_back_AU_c10 F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC PROG0 NOK NLE NSK NB0 ET ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 m4 c4 EH4 EA4 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 IB16 IB26 IB36 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 m7 px nx ED5 AN5 pS AS nS EBS SO7 RCR WS7 WN7 SN7 Sst SAP7 LA0x x2q x3q x4q X2 X3 X4 ELA6 m7a WM7a ivd ILd IHd m7b WM7b ST7b INI7 INW7 WBN ALEN1 ALEN2 ALEN3 BIM B16 ESS ESZ INF7 INS7 DFW DFS DFI DIW DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI SPU RCR8 WLEN8 RES Eb5s ESB d9 sB9 m9 ED9 SO9 ELR EBR Eh5s Ea5s Ep5s Ec5s XA6s ED9' OB9 d10 m10 ED10 WM10 OT0 OC0 OS0 OH0 LEd0 LL10 OB10 OTr d11 sB11 RNG11 pp0 pp1 pp2 pp3 pp4 pp5 pp6 pp7 pp8 pp9 pp10 pp11 pp12 pp13 pp14 FRg11 fc11 m11 FRM11 ED11 MC11 WM11 LL11 AFR11 DI11 FPA11 FU1 FK11 MI11 PF011 jst9 ST11 jc11 CC11c BST11 SL368b).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c08 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    let kf : bool := (ArmKit25A.flagD d1).1 in
    forall (FV : Z.b2z kf = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (WM6 : wmono psegs m5 m6),
    forall (MO6 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m6 c4 LA3 LBL3 errv3),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (REL6 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF6 : VmRepA.vm_wf d3),
    forall (CH6 : VmRepA.arena_chain psegs m6 (VmCells.mv_arena c4) (DState.d_arena d3) LA3),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m6),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (m7 : mem),
    forall (nbk : list (N * (aptrA * Z))),
    forall (NLk : list ablk3),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 (nbk ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (LRn : LibRepA.lbl_relA nbk NLk),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (AEF7 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (ZP7 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ A_ibiwStmt.ibiwX (ac_fr F + 256) a -> m7 (wa a) = m6 (wa a) /\ (wview psegs m6 (wa a) <> None -> wview psegs m7 (wa a) <> None)),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PERMnb : Permutation.Permutation (map fst nbk) (LibRepA.inf_blksA ist)),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (HA6x : Z -> option Z),
    forall (LX6 : LRA.librepAx srep_defA srep_infA trepA tfpA m6 d3 (pws c4) LA3 LBL3 HA6x),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    forall (SZW7 : StackA.stk_shz0 psegs m7 (ac_sp F) 4096),
    forall (m7a : mem),
    let W7a : list (Z * Z) := [(ac_fr F + 408, ac_fr F + 408 + 32); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] in
    forall (MU7a : munch W7a m7 m7a),
    forall (WM7a : wmono psegs m7 m7a),
    forall (SZW7a : StackA.stk_shz0 psegs m7a (ac_sp F) 4096),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (m7b : mem),
    forall (MU7b : munch [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)] m7a m7b),
    forall (WM7b : wmono psegs m7a m7b),
    forall (ST7b : rw_cells psegs m7b (ac_fr F + 256) [C8 (wz (if Z.b2z kf =? 1 then A1 + 16 else 0)); C4 (wz (if Z.b2z kf =? 1 then Prelim.zlength inb else 0))]),
    forall (HP7b : AHEAPa (ac_L F) RNG7 (ModelA.psa_m s7) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7b),
    forall (INW7 : In {| BA.AB.ab_kind := AB.ABHeap p4; BA.AB.ab_addr := A4; BA.AB.ab_size := 32784 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INI7 : In {| BA.AB.ab_kind := AB.ABHeap p1; BA.AB.ab_addr := A1; BA.AB.ab_size := 8208 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BIM : AddrAU.seg3_hi <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3) (is_self_blk ist) = Some (pS, AS, nS)),
    forall (ESS : Sst = AS + A_hookStmt.HOOK_HDR_A),
    forall (ESZ : Sst + ZiBackStmtA.ISTATE_SIZE_A <= AS + nS),
    forall (INS7 : In {| BA.AB.ab_kind := AB.ABHeap pS; BA.AB.ab_addr := AS; BA.AB.ab_size := nS |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INF7 : In {| BA.AB.ab_kind := AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := AF.fk_fsize cf |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DFW : A4 + 32784 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A4),
    forall (DFS : AS + nS <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= AS),
    forall (DFI : A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1),
    forall (ND7 : List.NoDup (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1),
    forall (INw3 : In (p4, A4, 32784) LA3),
    forall (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS),
    forall (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS),
    forall (WIH : AddrAU.seg3_hi <= A4 + 16),
    forall (WA16 : A4 mod 16 = 0),
    forall (WBK : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A4 /\ A4 + 32784 <= ATOP),
    forall (WBT : A4 + 32784 <= ATOP),
    forall (IBK : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (IBT : A1 + 8208 <= ATOP),
    forall (SBKs : AddrAU.seg3_hi <= AS /\ AS + nS <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (SN1 : 1 <= nS),
    forall (SBT : AS + nS <= ATOP),
    forall (CSW : forall bs : list byte, Z.of_nat (cells_size [CB (Z.to_nat ZiBackStmtA.WIN_A) bs]) = 32768),
    forall (NIB : 0 <= Prelim.zlength inb <= 8192),
    forall (LTB : Z.of_nat (length (Stdio.to_bytes inb)) = Prelim.zlength inb),
    forall (CCX7b : rw_cells psegs m7b (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (WLEN0 : arr_len (zt_win (DState.d_t d3)) = Z.of_N SC_WIN),
    forall (WLEN : arr_len (zt_win (DState.d_t d3)) = ZiBackStmtA.WIN_A),
    forall (Et5s : DState.d_t d5 = DState.d_t d3),
    forall (FKS : AS + nS <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (FKW : A4 + 32784 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A4),
    forall (FKI : A1 + 8208 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (FPA7 : fpA F RNG7),
    forall (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (m8 : mem),
    forall (j1b j2b : list byte),
    forall (RCR8 : - 2 ^ 31 <= InfBack.ibr_rc res < 2 ^ 31),
    forall (ZP8 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ ZiBackStmtA.zbXA (LRA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) (ac_fr F + 256) (ac_fr F + 400) (A4 + 16) ist a -> m8 (wa a) = m7b (wa a) /\ (wview psegs m7b (wa a) <> None -> wview psegs m8 (wa a) <> None)),
    forall (ZS8 : rw_cells psegs m8 (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA j1b Sst j2b)),
    forall (WIN8 : rw_cells psegs m8 (A4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (Stdio.to_bytes (arr_slice (InfBack.ibr_win res) 0 ZiBackStmtA.WIN_A))]),
    forall (CC8 : rw_cells psegs m8 (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0))),
    forall (OUT8 : ZiBackStmtA.ibout_rngA (InfBack.ibr_outs res)),
    forall (WLEN8 : arr_len (InfBack.ibr_win res) = ZiBackStmtA.WIN_A),
    forall (WBy8 : forall j : Z, 0 <= arr_get (InfBack.ibr_win res) j < 256),
    forall (RES : res = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))),
    forall (Eb5s : DState.d_blocks d5 = nbk ++ DState.d_blocks d3),
    forall (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist),
    forall (zz : zstrm),
    forall (d9 : DS),
    forall (sB9 : ModelA.PStateA),
    forall (RNG9 : ExecF.footprint),
    forall (FK79 : AFpZone.fpk (ac_L F) RNG7 RNG9),
    forall (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 : word),
    forall (FRg9 : bvmap 5 word),
    forall (fc9 : bv 32),
    forall (m9 : mem),
    forall (FRM9 : frm0 fc9),
    forall (ED9 : d9 = DState.sd_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res))) (ZHooksD.blk_remove (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))))),
    forall (HP9 : AHEAPa (ac_L F) RNG9 (ModelA.psa_m sB9) (map to_ablock ((ac_lb F ++ LA3) ++ LibRepA.lremA (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) (NLk ++ LBL3)) ++ ac_fk F) m9),
    forall (SO9 : ModelA.psa_so sB9 = ModelA.psa_so s7),
    forall (MI9 : mem_inv psegs m9),
    forall (RT9 : RtCellsA.rt_cellsA m9),
    forall (STK9 : stk psegs m9 (ac_lo F) (ac_sp F)),
    forall (ZP9 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ LA3) ++ LibRepA.lremA (is_self_blk (InfBack.ibr_s res)) (DState.d_blocks (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) (NLk ++ LBL3)) ++ ac_fk F) (ac_sp F) a -> ~ ac_fr F + 256 + 56 <= a < ac_fr F + 256 + 64 -> m9 (wa a) = m8 (wa a) /\ (wview psegs m8 (wa a) <> None -> wview psegs m9 (wa a) <> None)),
    forall (PV9 : rw_cells psegs m9 (ac_fr F + 256 + 56) [C8 (wz 0)]),
    ImplA.implMDA RNG9 ((let '(_, rce) := (zz, Z_OK, d9).1 in DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))) (zz, Z_OK, d9).2) sB9 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms') (MS (mkR (wz W24.AU_IB_RET_END) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) h0 h1 h2 s0 (wz (ac_sp F)) (wz Z_OK) h3 h4 h5 h6 h7 h8 h9 (wz (Z.b2z kf)) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (InfBack.ibr_rc res)) (wz (ac_fr F + 400)) (wz (ShadowA.shadow_of (ac_fr F))) (wz (ac_fr F + 256)) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) h10 h11 h12 h13) FRg9 (ret_pc (wz W24.AU_IB_RET_END)) fc9 None m9 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 kf FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 RNG7 LE7 m7 nbk NLk ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res SZW7 m7a W7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b ST7b HP7b INW7 INI7 WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI FPA7 SPU m8 j1b j2b RCR8 ZP8 ZS8 WIN8 CC8 OUT8 WLEN8 WBy8 RES Eb5s ESB zz d9 sB9 RNG9 FK79 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 FRg9 fc9 m9 FRM9 ED9 HP9 SO9 MI9 RT9 STK9 ZP9 PV9.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== THE ONE CLOSE: m6 (before inflateBackInit_) -> m9 (after inflateBackEnd) (11-15 A24A l.2807-3045) ==== *)
    (* ---- the state's block: nbk = [(b, _)], NLk = [its block]; inflateBackEnd took both out again ---- *)
    assert (NB1 : exists xb, nbk = [(is_self_blk ist, xb)]).
    { pose proof PERMnb as PM. unfold LRA.inf_blksA in PM. rewrite WBN in PM. cbn [LRA.oblkA] in PM.
      apply Permutation.Permutation_sym, Permutation.Permutation_length_1_inv in PM.
      destruct nbk as [|[b0 xb] [|y nb']]; cbn in PM; try discriminate PM.
      injection PM as E0. exists xb. rewrite E0. reflexivity. }
    destruct NB1 as ([px nx] & ->).
    destruct NLk as [|blkN NL']; [destruct LRn|].
    pose proof LRn as (_ & _ & LRn'). destruct NL' as [|yN NL'']; [|destruct LRn'].
    assert (EBN : blkN = (pS, AS, nS)).
    { cbn [LRA.bmapA app] in EBS. rewrite N.eqb_refl in EBS. injection EBS as E. exact E. }
    subst blkN.
    assert (ELR : LRA.lremA (is_self_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_s res))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d5
                          (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res))))
                    ([(pS, AS, nS)] ++ LBL3) = LBL3).
    { rewrite ESB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t].
      rewrite Eb5s. cbn [LRA.lremA app]. rewrite N.eqb_refl. reflexivity. }
    assert (EBR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove (is_self_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_s res))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d5
                          (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res))))
                  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3).
    { rewrite ESB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t].
      rewrite Eb5s. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove app]. rewrite N.eqb_refl. reflexivity. }
    rewrite ELR in HP9, ZP9. rewrite EBR in ED9. rewrite <- app_assoc in HP9, ZP9.
    (* ---- client addresses of the m6 heap list: below ATOP or from sp; the grant's block is not in that list ---- *)
    assert (CLB : forall a, AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) a -> a < ATOP \/ ac_sp F <= a).
    { intros a [H|[(iv & INiv & IVL & IVH)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      - right; clear - H; lia.
      - left. pose proof (AMI.AI_aci_img AI iv INiv) as I1. unfold AB.AIMG_HI in I1. clear - IVH I1 AL. lia.
      - left. pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP6 Hb) as (_ & _ & BB). clear - Hr BB. lia.
      - left. assert (A'R : 0 <= a' < 2^47).
        { destruct Ha' as [H|[(iv & INiv & IVL & IVH)|(cc & Ac & nc & Hb & Hr)]]; [clear - H AL; lia| |].
          - pose proof (AMI.AI_aci_img AI iv INiv) as I1. pose proof (AMI.AI_aci_lo AI iv INiv) as I2.
            unfold AB.AIMG_HI in I1. clear - IVL IVH I1 I2. lia.
          - pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP6 Hb) as (B0 & _ & BB). cbn in B0, BB. unfold AB.AIMG_HI in B0.
            clear - Hr B0 BB AH. lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite Z.shiftr_div_pow2 by (clear - A'R; lia). change (2 ^ 3) with 8. clear - A'R AL. Z.div_mod_to_equations. lia. }
    assert (NIN : ~ In (to_ablock (pS, AS, nS)) (AM.LBa F LA3 LBL3)).
    { pose proof ND7 as N. unfold AM.LBa in N |- *. cbn [app] in N.
      rewrite app_assoc, map_app in N. cbn [map] in N. rewrite <- app_assoc in N. cbn [app] in N.
      apply List.NoDup_remove_2 in N. rewrite app_assoc, map_app, <- app_assoc. exact N. }
    assert (INC : incl (AM.LBa F LA3 LBL3) (AM.LBa F LA3 ([(pS, AS, nS)] ++ LBL3))).
    { intros x Hx. unfold AM.LBa in *. apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx|Hx]; [left| right; exact Hx].
      apply in_map_iff in Hx as (b & <- & Hb). apply in_map. apply in_app_or in Hb. apply in_or_app.
      destruct Hb as [Hb|Hb]; [left; exact Hb| right]. apply in_app_or in Hb. apply in_or_app.
      destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply in_or_app; right; exact Hb]. }
    (* ---- what memset, au24_s6, inflateBack and inflateBackEnd kept of m7: the window, st .. c aside ---- *)
    assert (ZP79 : forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) a ->
              ~ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A) ->
              ~ (ac_fr F + 256 <= a < ac_fr F + 368) -> ~ (ac_fr F + 400 <= a < ac_fr F + 448) ->
              m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
              /\ (wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                  wview psegs m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha HC HW HS HS'. pose proof (CLB a HC) as CL.
      assert (E7a : m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)).
      { destruct (Z_lt_le_dec a ((ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)) as [L1|L1];
          [| destruct (Z_lt_le_dec a ((ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 512))
               as [L2|L2]].
        - apply MU7a. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha. subst W7a. cbn [outside]. rewrite NB5, SW5.
          clear - HS HS' CL L1 SB4 SB5 SB6 ALO ALS AL. unfold ARM_STACK_A in *. repeat split; try exact I; lia.
        - assert (IH : AddrAU.img_hi <= a)
            by (clear - L1 ALO ALS AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *;
                Z.div_mod_to_equations; lia).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZW7a, SZW7.
          rewrite (shz0_byteA m7a _ _ a SZW7a ltac:(rewrite SW5, NB5; clear - L1 L2; lia) IH).
          rewrite (shz0_byteA m7 _ _ a SZW7 ltac:(rewrite SW5, NB5; clear - L1 L2; lia) IH). reflexivity.
        - apply MU7a. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha. subst W7a. cbn [outside]. rewrite NB5, SW5.
          clear - HS HS' CL L2 SB4 SB5 SB6 ALO ALS AL. unfold ARM_STACK_A in *. repeat split; try exact I; lia. }
      assert (E7b : m7b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)).
      { apply MU7b. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Ha. cbn [outside].
        clear - HS HS'. repeat split; try exact I; lia. }
      assert (NZB : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.zbXA
                        (LRA.bmapA ([(is_self_blk ist, (px, nx))] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3)
                           ([(pS, AS, nS)] ++ LBL3))
                        (ac_fr F + 256) (ac_fr F + 400) (A4 + 16) ist a).
      { intros [Hs|[Hc|[Hw|(b & blk & Hb & Eb & Hr)]]].
        - unfold LRA.fp_strmA in Hs. apply HS. clear - Hs. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A in Hc. apply HS'. clear - Hc. lia.
        - exact (HW Hw).
        - unfold LRA.inf_blksA in Hb. rewrite WBN in Hb. cbn in Hb. destruct Hb as [<-|[]].
          rewrite EBS in Eb. injection Eb as Eb'. subst blk. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
          destruct HC as [H|[(iv & INiv & IVL & IVH)|[(b & Hb & Hr')|(a' & Ha' & Ea)]]].
          + clear - H Hr SBT SB5 SB6 ALO ALS. unfold ARM_STACK_A in *. lia.
          + pose proof (AMI.AI_aci_img AI iv INiv) as I1. unfold AB.AIMG_HI in I1. clear - IVH I1 Hr SBKs. lia.
          + assert (NE : b <> to_ablock (pS, AS, nS)) by (intros E; apply NIN; rewrite <- E; exact Hb).
            pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b (INC _ Hb) INS7 NE) as DJ.
            cbn in DJ. clear - DJ Hr Hr'. lia.
          + rewrite Ea in Hr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hr.
            assert (A'R : 0 <= a' < 2^47).
            { destruct Ha' as [H|[(iv & INiv & IVL & IVH)|(cc & Ac & nc & Hbc & Hrc)]]; [clear - H AL; lia| |].
              - pose proof (AMI.AI_aci_img AI iv INiv) as I1. pose proof (AMI.AI_aci_lo AI iv INiv) as I2.
                unfold AB.AIMG_HI in I1. clear - IVL IVH I1 I2. lia.
              - pose proof (AMI.AI_block_bounds AI _ _ _ _ _ _ HP6 Hbc) as (B0 & _ & BB). cbn in B0, BB. unfold AB.AIMG_HI in B0.
                clear - Hrc B0 BB AH. lia. }
            rewrite Z.shiftr_div_pow2 in Hr by (clear - A'R; lia). change (2 ^ 3) with 8 in Hr.
            clear - Hr A'R SBKs SBT AH. Z.div_mod_to_equations. lia. }
      destruct (ZP8 a Ha (aclient_inclA _ _ _ _ INC HC) NZB) as [E8 W8].
      destruct (ZP9 a Ha HC ltac:(intros H; apply HS; clear - H; lia)) as [E9 W9].
      split; [rewrite E9, E8, E7b, E7a; reflexivity| intros X7; apply W9, W8, WM7b, WM7a, X7]. }
    assert (ZP69 : forall a, 0 <= a < 2^64 -> AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) a ->
              ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
                 \/ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)) ->
              ~ (ac_fr F + 256 <= a < ac_fr F + 368) -> ~ (ac_fr F + 400 <= a < ac_fr F + 448) ->
              m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
              /\ (wview psegs m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                  wview psegs m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha HC HX HS HS'.
      destruct (ZP7 a Ha HC ltac:(intros [Hs|Hh]; [apply HS; unfold LRA.fp_strmA in Hs; clear - Hs; lia| apply HX; left; exact Hh]))
        as [E7 W7].
      destruct (ZP79 a Ha HC ltac:(intros Hw; apply HX; right; exact Hw) HS HS') as [E9 W9].
      split; [rewrite E9; exact E7| intros X6; apply W9, W7, X6]. }
    (* ---- the redzone between st and c at m6 (pscratchA's locals band at m, presFA over winA24 to m6) ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_fr F + 32) [] 448 jl [] [224%nat; 112%nat; 32%nat; 48%nat; 32%nat] LOC eq_refl) as LOCz.
    cbn [app mk_CB_cells] in LOCz.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 224 _] _) LOCz)) as RZ1.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 112 _] _) RZ1)) as RZ2.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 32 _] _) RZ2)) as RZm.
    clear RZ1 RZ2 LOCz.
    match type of RZm with rw_cells _ _ ?a _ => replace a with (ac_fr F + 368) in RZm by (cbn; lia) end.
    match type of RZm with rw_cells _ _ _ ?cs => assert (RZ6 : rw_cells psegs m6 (ac_fr F + 368) cs) end.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF06| |exact RZm].
      intros a Ha. cbn [cells_size csize] in Ha.
      right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
      split; [clear - Ha FSr; lia|]. unfold winA24, winVA, U24, V_A, A_V_OFF, A_V_SIZE.
      clear - Ha SB1 SB2 FBr FSr. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
      lia. }
    (* ---- st .. c mapped at both ends; the redzone kept ---- *)
    assert (CLFr : forall x, ac_fr F + 256 <= x < ac_fr F + 448 -> AMI.aclient_addr CI (AM.LBa F LA3 LBL3) (ac_sp F) x).
    { intros x Hx. right; right; left. exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)).
      split; [apply AM.In_LBa_fk; exact INFr|]. cbn [AB.ab_addr AB.ab_size]. clear - Hx FSr. lia. }
    assert (NXW : forall x, ac_fr F + 256 <= x < ac_fr F + 448 ->
                  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA x
                     \/ (A4 + 16 <= x < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))).
    { intros x Hx [Hh|Hw].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. clear - Hh Hx SB3. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in Hw. clear - Hw Hx DFW FSr. lia. }
    assert (RZK9 : forall x : word, ac_fr F + 368 <= bv_unsigned x < ac_fr F + 400 -> m9 x = m6 x).
    { intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
      assert (WX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (bv_unsigned x) = x)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa; apply Z_to_bv_bv_unsigned).
      assert (Hx' : ac_fr F + 256 <= bv_unsigned x < ac_fr F + 448) by (clear - Hx; lia).
      assert (HS1 : ~ (ac_fr F + 256 <= bv_unsigned x < ac_fr F + 368)) by (clear - Hx; lia).
      assert (HS2 : ~ (ac_fr F + 400 <= bv_unsigned x < ac_fr F + 448)) by (clear - Hx; lia).
      destruct (ZP69 (bv_unsigned x) XR (CLFr (bv_unsigned x) Hx') (NXW (bv_unsigned x) Hx') HS1 HS2) as [E _].
      rewrite WX in E. exact E. }
    assert (MPH9 : forall x : word, ac_fr F + 256 <= bv_unsigned x < ac_fr F + 448 -> m6 x <> None /\ m9 x <> None).
    { intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
      assert (WX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (bv_unsigned x) = x)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa; apply Z_to_bv_bv_unsigned).
      pose proof (CLFr _ Hx) as CLF.
      assert (M6 : m6 x <> None).
      { destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 368)) as [L1|L1];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 400)) as [L2|L2]].
        - refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m6 _ _ FRZ6 _ x _);
            [clear - SB3; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA; cbn; clear - Hx L1; lia].
        - refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m6 _ _ RZ6 _ x _);
            [clear - SB3; lia| cbn; clear - L1 L2; lia].
        - refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m6 _ _ CC6 _ x _);
            [clear - SB3; lia| cbn; clear - Hx L2; lia]. }
      split; [exact M6|].
      destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 312)) as [L1|L1];
        [| destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 320)) as [L2|L2]].
      - destruct (ZP9 (bv_unsigned x) XR CLF ltac:(clear - L1; lia)) as [E _]. rewrite !WX in E. rewrite E.
        refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m8 _ _ ZS8 _ x _);
          [clear - SB3; lia| cbn; clear - Hx L1; lia].
      - refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m9 _ _ PV9 _ x _);
          [clear - SB3; lia| cbn; clear - L1 L2; lia].
      - destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 368)) as [L3|L3];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 400)) as [L4|L4]].
        + destruct (ZP9 (bv_unsigned x) XR CLF ltac:(clear - L2; lia)) as [E _]. rewrite !WX in E. rewrite E.
          refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m8 _ _ ZS8 _ x _);
            [clear - SB3; lia| cbn; clear - L2 L3; lia].
        + rewrite (RZK9 x ltac:(clear - L3 L4; lia)). exact M6.
        + destruct (ZP9 (bv_unsigned x) XR CLF ltac:(clear - L2; lia)) as [E _]. rewrite !WX in E. rewrite E.
          refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m8 _ _ CC8 _ x _);
            [clear - SB3; lia| cbn; clear - Hx L4; lia]. }
    (* ---- the facts the close reads at m9 ---- *)
    assert (WIN9 : rw_cells psegs m9 (A4 + 16)
                     [CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes
                            (arr_slice (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res) 0
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))]).
    { eapply AH.rw_cells_agreeA; [exact WIN8|]. intros a Ha. rewrite CSW in Ha.
      refine (proj1 (ZP9 a _ _ _)); [clear - Ha WBK WBT AH; lia| |].
      - right; right; left. exists (AB.mkABlock (AB.ABHeap p4) A4 32784).
        split.
        + apply in_or_app; left. change (AB.mkABlock (AB.ABHeap p4) A4 32784) with (to_ablock (p4, A4, 32784)).
          apply in_map. apply in_or_app; right. apply in_or_app; left. exact INw3.
        + cbn [AB.ab_addr AB.ab_size]. clear - Ha. lia.
      - clear - Ha DFW FSr. lia. }
    assert (AEF9 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m9 d5).
    { pose proof HCI as (_ & (iv1 & IN1c & L1c & H1c) & (iv2 & IN2c & L2c & H2c)).
      pose proof (AMI.AI_aci_img AI _ IN1c) as I1. pose proof (AMI.AI_aci_img AI _ IN2c) as I2.
      pose proof (AMI.AI_aci_lo AI _ IN1c) as I1'. pose proof (AMI.AI_aci_lo AI _ IN2c) as I2'.
      unfold AB.AIMG_HI in I1, I2.
      assert (KA : forall A0 cs, rw_cells psegs m7 A0 cs ->
                   ((fst iv1 <= A0 /\ A0 + Z.of_nat (cells_size cs) <= snd iv1)
                    \/ (fst iv2 <= A0 /\ A0 + Z.of_nat (cells_size cs) <= snd iv2)) ->
                   rw_cells psegs m9 A0 cs).
      { intros A0 cs RC HR. eapply AH.rw_cells_agreeA; [exact RC|]. intros a Ha.
        refine (proj1 (ZP79 a _ _ _ _ _)).
        - clear - Ha HR I1 I2 I1' I2'. lia.
        - right; left. destruct HR as [HR|HR]; [exists iv1| exists iv2]; split; [assumption| | assumption| ];
            clear - Ha HR; lia.
        - clear - Ha HR I1 I2 WBK. lia.
        - clear - Ha HR I1 I2 SB3. lia.
        - clear - Ha HR I1 I2 SB3. lia. }
      destruct AEF7 as (C1 & C2 & C3 & (rest & RL & C4)).
      unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
      split; [apply (KA _ _ C1); left; cbn; clear - L1c H1c; lia|].
      split; [apply (KA _ _ C2); left; cbn; clear - L1c H1c; lia|].
      split; [apply (KA _ _ C3); left; cbn; clear - L1c H1c; lia|].
      exists rest. split; [exact RL|]. apply (KA _ _ C4). right.
      (*      (2.115 s in a24cd3): the extension's size by vm_compute, so that cbn never meets the unary 4096 *)
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        replace (Z.of_nat (cells_size cs)) with 4096 by (vm_compute; reflexivity) end.
      clear - L2c H2c. lia. }
    (* the library at m9: the new window (lrx_win_updA), the rest of its footprint kept (libkeepA over ZP69) *)
    assert (KPW : LRA.keepsA m6 m9 (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.lib_fpA tfpA d3 (pws c4) LA3 LBL3 HA6x a
                                        /\ ~ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))).
    { eapply (libkeepA F LA3 LBL3 (ac_sp F) m6 m9
                (fun a => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
                           \/ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))
                          \/ (ac_fr F + 256 <= a < ac_fr F + 368) \/ (ac_fr F + 400 <= a < ac_fr F + 448))
                (fun a => A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A) d3 (pws c4) HA6x);
        [ exact AOKs | exact HP6 | | | exact HP9 | intros x Hx; exact Hx | exact LX6 ].
      - intros a Ha HC HX. apply (ZP69 a Ha HC); intros H; apply HX; [left| right; left| right; right]; exact H.
      - intros a [[Hh|Hw]|[Hs|Hc]]; [left; exact Hh| right; left; exact Hw| right; right; clear - Hs; lia| right; right; clear - Hc; lia]. }
    pose proof (lrx_win_updA _ _ _ F m6 m9 d3 (pws c4) LA3 LBL3 HA6x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res)
                  LA0 p4 A4 (p3, A3, 32784) (p2, A2, 16400) (p1, A1, 8208) HP6 LX6 ELA WIN9 KPW WLEN8 WBy8) as LXW.
    assert (Eh5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d3)
      by (rewrite ED5; reflexivity).
    assert (Ea5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d3)
      by (rewrite ED5; reflexivity).
    assert (Ep5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d3)
      by (rewrite ED5; reflexivity).
    assert (Ec5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d3)
      by (rewrite ED5; reflexivity).
    assert (LR9 : LIBWA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res) m9
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3))
                    (pws c4) LA3 ([] ++ LBL3)).
    { unfold LIBWA. exists HA6x. cbn [app].
      apply (LVM HA6x m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d3
                            (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res))) _ (pws c4) LA3 LBL3 LXW);
        rewrite ED9;
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks];
        [exact Eh5s| reflexivity| reflexivity| exact Ea5s]. }
    assert (ARB9 : AM.arena_blocks_ofA
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)) LA3).
    { pose proof (AM.arena_chain_blocks_ofA _ _ _ _ CH6) as X. unfold AM.arena_blocks_ofA in *. rewrite ED9.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks].
      rewrite Ea5s. exact X. }
    pose proof (VmRepA.vw_alloc_n _ WF6) as XA6s.
    (* ---- the close at LIBWA (old window in the D-state), then the new window put in (minvo_setwinA) ---- *)
    destruct (close_callA24w (LIBWA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res))
                (lr_frame_LIBWA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res)) F RNG4 RNG9 d3
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3))
                s sB9 m6 m9 c4 LA3 LBL3 [] errv3 (ac_sp F)
                (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a
                          \/ (A4 + 16 <= a < A4 + 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))
                (ac_fr F + 256) (ac_fr F + 448)) as [MO9W PF69c].
    1: exact AOK.
    1: exact MO6.
    1-2: clear - ALS; unfold ARM_STACK_A in *; lia.
    1: exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE7 FK79).
    1-3: clear; lia.
    1-2: reflexivity.
    1: exact RZK9.
    1: exact MPH9.
    1: intros a Ha HC HX HL; apply ZP69; [exact Ha| exact HC| exact HX| clear - HL; lia| clear - HL; lia].
    1: { intros a [Hh|Hw]; [right; left; exact Hh|]. left. exists (p4, A4, 32784).
         split; [rewrite ELA; apply lib_arena_app4A|].
         unfold ab3_addr, ab3_size, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in *; cbn [fst snd]; clear - Hw; lia. }
    1: { intros a [Hh|Hw]; [right; exact Hh|]. left. exists (p4, A4, 32784). split; [exact INw3|].
         unfold ab3_addr, ab3_size, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in *; cbn [fst snd]; clear - Hw; lia. }
    1: exact HP9.
    1: rewrite SO9; exact SO7.
    1: rewrite ED9; exact AEF9.
    1: exact MI9.
    1: exact RT9.
    1: exact STK9.
    1: rewrite ED9, ED5; exact REL6.
    1: { rewrite ED9, ED5. destruct WF6; constructor; cbn; try assumption.
         clear - EN3 EN2 EN1 RMA AN5 XA6s. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia. }
    1: rewrite ED9; exact Ea5s.
    1: reflexivity.
    1: rewrite ED9; exact Ep5s.
    1: rewrite ED9; exact Ec5s.
    1: exact LR9.
    1: exact ARB9.
    pose proof (minvo_setwinA _ _ _ _ _ _ _ _ _ _ MO9W) as MO9.
    assert (ED9' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3))
                     (zt_set_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t d9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)))
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win res)) = d9).
    { rewrite ED9. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t]. rewrite Et5s. reflexivity. }
    rewrite ED9' in MO9. cbn [app] in MO9.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_END)
      by (clear; unfold W24.AU_IB_RET_END; cbn; lia).
    cbn [fst]. cbv iota.
    assert (MC9 : MemInvAc LIB hp AI glob_shzA F RNG9 d9 sB9 m9 c4)
      by (apply (proj2 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG9 d9 sB9 m9 c4)); exists LA3, LBL3, errv3; exact MO9).
    assert (FPA9 : fpA F RNG9)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG7 RNG9 RNG9 d9 sB9 m9 c4
                  AOKs MC9 FK79 FPA7).
    assert (OB9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d9 + 239 + 239 < 2^63).
    { rewrite ED9. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks].
      rewrite ED5. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks].
      rewrite EO3, EO2, EO1. pose proof RM as (_ & _ & ROB). clear - ROB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia. }
    (* the flag's int range without a destruct of kf in this context (      1.14 s in a24cd3) *)
    assert (KFR : forall b : bool, -2^31 <= (if b then 1 else 0) < 2^31) by (clear; intros []; cbn; lia).
    exact (inf_back_AU_c09 F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC DI PROG0 NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 PF06 IB16 IB26 IB36 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 RNG7 LE7 m7 px nx ED5 AN5 pS AS nS EBS SO7 RCR WS7 WN7 SN7 Sst SAP7 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 m7a WM7a ivd ILd IHd m7b WM7b ST7b INI7 INW7 WBN ALEN1 ALEN2 ALEN3 BIM B16 ESS ESZ INF7 INS7 DFW DFS DFI DIW DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI SPU m8 j1b j2b RCR8 ZS8 CC8 OUT8 WLEN8 RES Eb5s ESB zz d9 sB9 RNG9 FK79 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 FRg9 fc9 m9 FRM9 ED9 SO9 ZP9 PV9 ELR EBR ZP79 CLFr Eh5s Ea5s Ep5s Ec5s XA6s PF69c ED9' MC9 FPA9 OB9 KFR).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c07 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 a0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    let kf : bool := (ArmKit25A.flagD d1).1 in
    forall (FV : Z.b2z kf = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (WM6 : wmono psegs m5 m6),
    forall (MO6 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m6 c4 LA3 LBL3 errv3),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (REL6 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF6 : VmRepA.vm_wf d3),
    forall (CH6 : VmRepA.arena_chain psegs m6 (VmCells.mv_arena c4) (DState.d_arena d3) LA3),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m6),
    forall (LRL6 : LRA.lbl_relA (DState.d_blocks d3) LBL3),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (zr : zstrm),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (m7 : mem),
    forall (nbk : list (N * (aptrA * Z))),
    forall (NLk : list ablk3),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 (nbk ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (LRn : LibRepA.lbl_relA nbk NLk),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (AEF7 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (ZP7 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ A_ibiwStmt.ibiwX (ac_fr F + 256) a -> m7 (wa a) = m6 (wa a) /\ (wview psegs m6 (wa a) <> None -> wview psegs m7 (wa a) <> None)),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PERMnb : Permutation.Permutation (map fst nbk) (LibRepA.inf_blksA ist)),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (HA6x : Z -> option Z),
    forall (LX6 : LRA.librepAx srep_defA srep_infA trepA tfpA m6 d3 (pws c4) LA3 LBL3 HA6x),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    forall (SZW7 : StackA.stk_shz0 psegs m7 (ac_sp F) 4096),
    forall (m7a : mem),
    let W7a : list (Z * Z) := [(ac_fr F + 408, ac_fr F + 408 + 32); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] in
    forall (MU7a : munch W7a m7 m7a),
    forall (WM7a : wmono psegs m7 m7a),
    forall (SZW7a : StackA.stk_shz0 psegs m7a (ac_sp F) 4096),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (m7b : mem),
    forall (MU7b : munch [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)] m7a m7b),
    forall (WM7b : wmono psegs m7a m7b),
    forall (ST7b : rw_cells psegs m7b (ac_fr F + 256) [C8 (wz (if Z.b2z kf =? 1 then A1 + 16 else 0)); C4 (wz (if Z.b2z kf =? 1 then Prelim.zlength inb else 0))]),
    forall (HP7b : AHEAPa (ac_L F) RNG7 (ModelA.psa_m s7) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7b),
    forall (INW7 : In {| BA.AB.ab_kind := AB.ABHeap p4; BA.AB.ab_addr := A4; BA.AB.ab_size := 32784 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INI7 : In {| BA.AB.ab_kind := AB.ABHeap p1; BA.AB.ab_addr := A1; BA.AB.ab_size := 8208 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (GRS : ZRepA.grant_atA A_hookStmt.HOOK_HDR_A (LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) (is_self_blk ist) Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BIM : AddrAU.seg3_hi <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3) (is_self_blk ist) = Some (pS, AS, nS)),
    forall (ESS : Sst = AS + A_hookStmt.HOOK_HDR_A),
    forall (ESZ : Sst + ZiBackStmtA.ISTATE_SIZE_A <= AS + nS),
    forall (INS7 : In {| BA.AB.ab_kind := AB.ABHeap pS; BA.AB.ab_addr := AS; BA.AB.ab_size := nS |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INF7 : In {| BA.AB.ab_kind := AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := AF.fk_fsize cf |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DFW : A4 + 32784 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A4),
    forall (DFS : AS + nS <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= AS),
    forall (DFI : A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1),
    forall (ND7 : List.NoDup (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1),
    forall (INw3 : In (p4, A4, 32784) LA3),
    forall (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS),
    forall (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS),
    forall (WIH : AddrAU.seg3_hi <= A4 + 16),
    forall (WA16 : A4 mod 16 = 0),
    forall (WBK : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A4 /\ A4 + 32784 <= ATOP),
    forall (WBT : A4 + 32784 <= ATOP),
    forall (IBK : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (IBT : A1 + 8208 <= ATOP),
    forall (SBKs : AddrAU.seg3_hi <= AS /\ AS + nS <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (SN1 : 1 <= nS),
    forall (SBT : AS + nS <= ATOP),
    forall (CSW : forall bs : list byte, Z.of_nat (cells_size [CB (Z.to_nat ZiBackStmtA.WIN_A) bs]) = 32768),
    forall (NIB : 0 <= Prelim.zlength inb <= 8192),
    forall (LTB : Z.of_nat (length (Stdio.to_bytes inb)) = Prelim.zlength inb),
    forall (ZST7b : ShadowA.shz0 psegs m7b (ac_fr F + 256) 112),
    forall (CCX7b : rw_cells psegs m7b (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (WLEN0 : arr_len (zt_win (DState.d_t d3)) = Z.of_N SC_WIN),
    forall (WLEN : arr_len (zt_win (DState.d_t d3)) = ZiBackStmtA.WIN_A),
    forall (Et5s : DState.d_t d5 = DState.d_t d3),
    forall (FKS : AS + nS <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (FKW : A4 + 32784 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A4),
    forall (FKI : A1 + 8208 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (FPA7 : fpA F RNG7),
    forall (FQ1 : ExecF.rng RNG7 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FQ2 : ExecF.rng RNG7 (ShadowA.shadow_of (ac_lo F)) (ShadowA.shadow_of (ABase.al_top (ac_L F)) - ShadowA.shadow_of (ac_lo F))),
    forall (FQ3 : ExecF.rng RNG7 65536 (AddrAU.seg3_hi - 65536)),
    forall (FQ4 : ExecF.rng RNG7 (ShadowA.shadow_of 65536) (ShadowA.shadow_of AddrAU.seg3_hi - ShadowA.shadow_of 65536)),
    forall (FQ8 : ExecF.rng RNG7 (ac_fr F) 2048),
    forall (FQ9 : ExecF.rng RNG7 (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall ms' : machine_state, ZiBackStmtA.ib_postA AI (wz W24.AU_IB_RET_BACK) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (wz (ac_sp F)) (wz (Z.b2z kf)) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (ac_fr F + 160)) (wz (ac_fr F + 400)) (wz (ShadowA.shadow_of (ac_fr F))) (wz (ac_fr F + 256)) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) (ac_L F) RNG7 (ModelA.psa_m s7) (ac_lb F ++ LA3 ++ NLk ++ LBL3) (ac_fk F) (LRA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) (ac_lo F) (ac_fr F + 256) Sst (A4 + 16) (ac_fr F + 400) (A1 + 16) (wz 0) ist m7b (InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))) ms' -> ExecF.evtF psegs RNG7 (fun ms'0 : machine_state => ImplA.implMDA RNG7 (DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) zr)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))) (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) s7 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms'1 : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms'1) ms'0) ms'.
  Proof.
    intros F RNG d s s0 a0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 kf FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 LRL6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 m7 nbk NLk ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res SZW7 m7a W7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b ST7b HP7b INW7 INI7 GRS WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW NIB LTB ZST7b CCX7b WLEN0 WLEN Et5s FKS FKW FKI FPA7 FQ1 FQ2 FQ3 FQ4 FQ8 FQ9 SPU.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    intros ms8 PO8.
    (* ==== back from inflateBack (m8): a0 = ibr_rc res; the window, the ctx and the z_stream as its post gives them ==== *)
    destruct PO8 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & FRg8 & fc8 & m8 & j1b & j2b
                     & -> & FRM8 & RCR8 & HP8 & MI8 & RT8 & STK8 & SZ8 & ZP8 & ZS8 & WIN8 & CC8 & OUT8 & WLEN8 & WBy8).
    assert (RES : res = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist
                          (zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb)
                          {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))).
    { unfold res, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ib_in_nA.
      destruct kf; cbn [negb fst snd]; [rewrite Z.add_0_r| ]; reflexivity. }
    rewrite <- RES in RCR8, WIN8, CC8, OUT8, WLEN8, WBy8 |- *.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_BACK)
      by (clear; unfold W24.AU_IB_RET_BACK; cbn; lia).
    rewrite SPU in STK8, SZ8, ZP8.
    assert (Eb5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d5
                   = nbk ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3) by (rewrite ED5; reflexivity).
    assert (ESB : is_self_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_s res) = is_self_blk ist)
      by (rewrite RES; reflexivity).
    (* st's zero shadow at m8: the shadow of fake-frame bytes, outside what inflateBack writes *)
    assert (ZST8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m8 (ac_fr F + 256)
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in ZST7b |- *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bytes_at_agreeL; [exact ZST7b|]. intros x Hx.
      rewrite repeat_length in Hx.
      assert (XR : ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 32 <= x
                   < ac_fr F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 46).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA in Hx.
        rewrite AM.shadow_of_div in Hx. rewrite AM.nshz_val in Hx by (clear - FR0; lia).
        clear - Hx FR8 FR0. Z.div_mod_to_equations. lia. }
      assert (A8 : x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of
                         (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)))
        by (rewrite AM.shadow_of_div; clear - XR; Z.div_mod_to_equations; lia).
      rewrite A8. refine (proj1 (ZP8 _ _ _ _)).
      - rewrite <- A8. clear - XR SB3 SB4 AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        Z.div_mod_to_equations. lia.
      - right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)). split.
        + right; right. exists cf, (ac_fr F), (AF.fk_fsize cf). split; [apply in_or_app; right; exact INFr|].
          clear - XR FSr FR8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia.
        + rewrite AM.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
          rewrite Z.shiftr_div_pow2 by (clear - XR; lia). change (2 ^ 3) with 8. clear - XR. Z.div_mod_to_equations. lia.
      - rewrite <- A8. intros [Hs|[Hc|[Hw|(b & blk & Hb & Eb & Hr)]]].
        + unfold LRA.fp_strmA in Hs. clear - Hs XR FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. rewrite AM.shadow_of_div in SB1, SB2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
          Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A in Hc. clear - Hc XR FBr FSr SB1 SB2.
          unfold AB.ablk, AB.KLS, AB.AIMG_HI in *. rewrite AM.shadow_of_div in SB1, SB2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
          Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in Hw. clear - Hw XR WBK SB1 SB2 FR0.
          rewrite AM.shadow_of_div in SB1, SB2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
          Z.div_mod_to_equations. lia.
        + unfold LRA.inf_blksA in Hb. rewrite WBN in Hb. cbn in Hb. destruct Hb as [<-|[]].
          rewrite EBS in Eb. injection Eb as Eb'. subst blk. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
          clear - Hr XR SBKs SB1 SB2 FR0. rewrite AM.shadow_of_div in SB1, SB2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
          Z.div_mod_to_equations. lia. }
    (* ==== + 0x352c: s5 = rc; inflateBackEnd(st) (W24.au24_s7), the call (zib_endA) ==== *)
    eapply (W24.au24_s7 FRg8 fc8 (ac_sp F) (V_A F) (ac_fr F) _ RNG7 m8
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_rc res));
      [exact RCR8| clear - SB3; lia| clear - SB4 AH; lia|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2.zib_endA AI RESV zib_libA_r2
                (ac_L F) RNG7 _ s7 (ac_lb F ++ LA3) (NLk ++ LBL3) (ac_fk F) m8
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                FRg8 fc8 (ac_lo F) (ac_fr F + 256) Sst j1b j2b
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_s res) zr).
      1: rewrite <- app_assoc; exact HP8.
      1: exact RESVOK.
      1: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t];
         rewrite Eb5s; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lbl_relA_app _ _ _ _ LRn LRL6).
      1: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_t];
         rewrite Eb5s, ESB; exact GRS.
      1: exact MI8.
      1: exact RT8.
      1: rewrite SPU; exact STK8.
      1: exact ALO.
      1: clear - ALO AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia.
      1: rewrite SPU; clear - ALS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibewStmt.IBEW_STACK_A, AB.AFREE_STACK, ARM_STACK_A in *; lia.
      1: rewrite SPU; exact TOP.
      1: rewrite SPU; clear - A32; Z.div_mod_to_equations; lia.
      1: rewrite SPU; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ8 |- *;
         eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ8];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibewStmt.IBEW_STACK_A, AB.AFREE_STACK,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A;
         clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A in *; lia.
      1: reflexivity.
      1: vm_compute; reflexivity.
      1: exact FRM8.
      1: apply atraces_inA; [exact ATR|]; unfold ATRACES_A; repeat (first [left; reflexivity| right]).
      1: exact ZS8.
      1: clear - FR8; Z.div_mod_to_equations; lia.
      1: clear - SB3; lia.
      1: exact ZST8.
      1: clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA, A_V_OFF, A_V_SIZE in *; lia.
      1: clear - SB3; lia.
      1: left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - SB4 SB5; lia.
      1: exists cf, (ac_fr F), (AF.fk_fsize cf); split; [exact INFr|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - FSr; lia.
      1: exact FQ1.
      1: exact FQ2.
      1: exact FQ3.
      1: exact FQ4.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ8|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear; lia.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ9|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA;
         rewrite AM.nshz_val by (clear - FR0; lia); rewrite !AM.shadow_of_div; clear - FR0 FR8; Z.div_mod_to_equations; lia. }
    cbv beta. intros [[zz rce] d9] sB9 RNG9 ms9 PO9.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibewStmt.ibew_postA in PO9. cbv beta iota in PO9.
    destruct PO9 as (FK79 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & FRg9 & fc9 & m9
                     & -> & FRM9 & RC9 & ED9 & HP9 & SO9 & MI9 & RT9 & STK9 & SZ9 & ZP9 & PV9 & ZST9).
    subst rce. rewrite SPU in STK9, SZ9, ZP9.
    exact (inf_back_AU_c08 F RNG d s s0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist d5 s7 RNG7 LE7 m7 nbk NLk ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 SZW7 m7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b ST7b HP7b INW7 INI7 WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW NIB LTB CCX7b WLEN0 WLEN Et5s FKS FKW FKI FPA7 SPU m8 j1b j2b RCR8 ZP8 ZS8 WIN8 CC8 OUT8 WLEN8 WBy8 RES Eb5s ESB zz d9 sB9 RNG9 FK79 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 FRg9 fc9 m9 FRM9 ED9 HP9 SO9 MI9 RT9 STK9 ZP9 PV9).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c06 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 a0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    let kf : bool := (ArmKit25A.flagD d1).1 in
    forall (FV : Z.b2z kf = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (INBB : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (WM6 : wmono psegs m5 m6),
    forall (MO6 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m6 c4 LA3 LBL3 errv3),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (REL6 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF6 : VmRepA.vm_wf d3),
    forall (CH6 : VmRepA.arena_chain psegs m6 (VmCells.mv_arena c4) (DState.d_arena d3) LA3),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m6),
    forall (LRL6 : LRA.lbl_relA (DState.d_blocks d3) LBL3),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (zr : zstrm),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (FR7 : bvmap 5 word),
    forall (fc7 : bv 32),
    forall (m7 : mem),
    forall (nbk : list (N * (aptrA * Z))),
    forall (NLk : list ablk3),
    forall (FRM7 : frm0 fc7),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 (nbk ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (LRn : LibRepA.lbl_relA nbk NLk),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (AEF7 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (ZP7 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ A_ibiwStmt.ibiwX (ac_fr F + 256) a -> m7 (wa a) = m6 (wa a) /\ (wview psegs m6 (wa a) <> None -> wview psegs m7 (wa a) <> None)),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PERMnb : Permutation.Permutation (map fst nbk) (LibRepA.inf_blksA ist)),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (jz1 jz2 : list byte),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (HA6x : Z -> option Z),
    forall (LX6 : LRA.librepAx srep_defA srep_infA trepA tfpA m6 d3 (pws c4) LA3 LBL3 HA6x),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    forall (SZW7 : StackA.stk_shz0 psegs m7 (ac_sp F) 4096),
    forall (gz0 gz1 gz2 gz7 gz8 gz9 gz10 gz11 gz12 gz13 : word),
    forall (m7a : mem),
    let W7a : list (Z * Z) := [(ac_fr F + 408, ac_fr F + 408 + 32); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] in
    forall (MU7a : munch W7a m7 m7a),
    forall (WM7a : wmono psegs m7 m7a),
    forall (SZW7a : StackA.stk_shz0 psegs m7a (ac_sp F) 4096),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (m7b : mem),
    forall (MU7b : munch [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)] m7a m7b),
    forall (WM7b : wmono psegs m7a m7b),
    forall (MI7b : mem_inv psegs m7b),
    forall (ST7b : rw_cells psegs m7b (ac_fr F + 256) [C8 (wz (if Z.b2z kf =? 1 then A1 + 16 else 0)); C4 (wz (if Z.b2z kf =? 1 then Prelim.zlength inb else 0))]),
    forall (HP7b : AHEAPa (ac_L F) RNG7 (ModelA.psa_m s7) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7b),
    forall (RT7b : RtCellsA.rt_cellsA m7b),
    forall (STK7b : stk psegs m7b (ac_lo F) (ac_sp F)),
    forall (ROM7b : forall x : word, 65536 <= bv_unsigned x < AddrAU.seg1_hi -> m7b x = None),
    forall (SZI7b : StackA.stk_shz0 psegs m7b (ac_sp F) ZiBackStmtA.IB_STACK_A),
    forall (SWI7b : ShadowWrA.stk_shw psegs m7b (ac_sp F) ZiBackStmtA.IB_STACK_A),
    forall (INW7 : In {| BA.AB.ab_kind := AB.ABHeap p4; BA.AB.ab_addr := A4; BA.AB.ab_size := 32784 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INI7 : In {| BA.AB.ab_kind := AB.ABHeap p1; BA.AB.ab_addr := A1; BA.AB.ab_size := 8208 |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (GRS : ZRepA.grant_atA A_hookStmt.HOOK_HDR_A (LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) (is_self_blk ist) Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BIM : AddrAU.seg3_hi <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3) (is_self_blk ist) = Some (pS, AS, nS)),
    forall (ESS : Sst = AS + A_hookStmt.HOOK_HDR_A),
    forall (ESZ : Sst + ZiBackStmtA.ISTATE_SIZE_A <= AS + nS),
    forall (INS7 : In {| BA.AB.ab_kind := AB.ABHeap pS; BA.AB.ab_addr := AS; BA.AB.ab_size := nS |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (INF7 : In {| BA.AB.ab_kind := AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := AF.fk_fsize cf |} (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DFW : A4 + 32784 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A4),
    forall (DFS : AS + nS <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= AS),
    forall (DFI : A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1),
    forall (ND7 : List.NoDup (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)),
    forall (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1),
    forall (INw3 : In (p4, A4, 32784) LA3),
    forall (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS),
    forall (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS),
    forall (WSHZ : ShadowA.shz psegs m7b (A4 + 16) ZiBackStmtA.WIN_A),
    forall (WAW : Callee6a.asan_win m7b (A4 + 16) ZiBackStmtA.WIN_A),
    forall (WAM : LayoutA.amem_rng (A4 + 16) ZiBackStmtA.WIN_A),
    forall (WIH : AddrAU.seg3_hi <= A4 + 16),
    forall (WR1 : ExecF.rng RNG7 (A4 + 16) ZiBackStmtA.WIN_A),
    forall (WR2 : ExecF.rng RNG7 (ShadowA.shadow_of (A4 + 16)) (Z.of_nat (ShadowA.nshz (A4 + 16) ZiBackStmtA.WIN_A))),
    forall (WWS : ZiBackStmtA.win_shA RNG7 (A4 + 16) ZiBackStmtA.WIN_A),
    forall (WA16 : A4 mod 16 = 0),
    forall (WBK : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A4 /\ A4 + 32784 <= ATOP),
    forall (WBT : A4 + 32784 <= ATOP),
    forall (IBK : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (IBT : A1 + 8208 <= ATOP),
    forall (SBKs : AddrAU.seg3_hi <= AS /\ AS + nS <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= AS /\ AS + nS <= ATOP),
    forall (SN1 : 1 <= nS),
    forall (SBT : AS + nS <= ATOP),
    forall (CSW : forall bs : list byte, Z.of_nat (cells_size [CB (Z.to_nat ZiBackStmtA.WIN_A) bs]) = 32768),
    forall (WIN7b : rw_cells psegs m7b (A4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (Stdio.to_bytes (arr_slice (zt_win (DState.d_t d3)) 0 ZiBackStmtA.WIN_A))]),
    forall (NIB : 0 <= Prelim.zlength inb <= 8192),
    forall (LTB : Z.of_nat (length (Stdio.to_bytes inb)) = Prelim.zlength inb),
    forall (BI7b : bytes_at psegs m7b (A1 + 16) (Stdio.to_bytes inb)),
    forall (ZSI7b : rw_cells psegs m7b (ac_fr F + 256) (ZiBackStmtA.zstrm_back_in_cellsA (if kf then A1 + 16 else 0) (Prelim.zlength (if kf then inb else [])) (firstn 44 (skipn 12 jz1)) Sst jz2)),
    forall (ZST7b : ShadowA.shz0 psegs m7b (ac_fr F + 256) 112),
    forall (ZC7b : ShadowA.shz0 psegs m7b (ac_fr F + 400) 48),
    forall (CCX7b : rw_cells psegs m7b (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (WLEN0 : arr_len (zt_win (DState.d_t d3)) = Z.of_N SC_WIN),
    forall (WBYTES : forall j : Z, 0 <= arr_get (zt_win (DState.d_t d3)) j < 256),
    forall (WLEN : arr_len (zt_win (DState.d_t d3)) = ZiBackStmtA.WIN_A),
    forall (Et5s : DState.d_t d5 = DState.d_t d3),
    forall (TB1 : ShadowA.shz0 psegs m7b ZiBackStmtA.IB_LENFIX_A 2048),
    forall (TB2 : ShadowA.shz0 psegs m7b ZiBackStmtA.IB_DISTFIX_A 128),
    forall (TB3 : ShadowA.shz psegs m7b ZiBackStmtA.IB_ORDER_A 38),
    forall (TB4 : ShadowA.shz psegs m7b AddrAU.d_inflate_table__lbase 62),
    forall (TB5 : ShadowA.shz psegs m7b AddrAU.d_inflate_table__lext 62),
    forall (TB6 : ShadowA.shz0 psegs m7b AddrAU.d_inflate_table__dbase 64),
    forall (TB7 : ShadowA.shz0 psegs m7b AddrAU.d_inflate_table__dext 64),
    forall (SHB7b : ShadowA.shbase_ok psegs m7b),
    forall (UAR7b : StackA.uar_on psegs m7b),
    forall (SR1 : ExecF.rng RNG7 Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (SR2 : ExecF.rng RNG7 (ShadowA.shadow_of Sst) (Z.of_nat (ShadowA.nshz Sst ZiBackStmtA.ISTATE_SIZE_A))),
    forall (FKS : AS + nS <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (FKW : A4 + 32784 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A4),
    forall (FKI : A1 + 8208 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (FPA7 : fpA F RNG7),
    forall (FQ1 : ExecF.rng RNG7 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FQ2 : ExecF.rng RNG7 (ShadowA.shadow_of (ac_lo F)) (ShadowA.shadow_of (ABase.al_top (ac_L F)) - ShadowA.shadow_of (ac_lo F))),
    forall (FQ3 : ExecF.rng RNG7 65536 (AddrAU.seg3_hi - 65536)),
    forall (FQ4 : ExecF.rng RNG7 (ShadowA.shadow_of 65536) (ShadowA.shadow_of AddrAU.seg3_hi - ShadowA.shadow_of 65536)),
    forall (FQ5 : AFake_iface.afake_rng (ac_L F) RNG7),
    forall (FQ8 : ExecF.rng RNG7 (ac_fr F) 2048),
    forall (FQ9 : ExecF.rng RNG7 (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F),
    forall (BR7b : ZiBackStmtA.brep_infA m7b (LRA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) Sst (A4 + 16) ist),
    forall (INX7 : forall a : Z, A1 <= a < A1 + 8208 -> ~ ZiBackStmtA.zbXA (LRA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) (ac_fr F + 256) (ac_fr F + 400) (A4 + 16) ist a),
    ExecF.evtF psegs RNG7 (fun ms' : machine_state => ImplA.implMDA RNG7 (DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) zr)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))) (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) s7 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W24.AU_IB_RET_BACK) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) gz0 gz1 gz2 s0 (wz (ac_sp F)) (wz (ac_fr F + 256)) (wz AddrAU.f_ib_in) (wz (ac_fr F + 400)) (wz AddrAU.f_ib_out) (wz (ac_fr F + 400)) gz7 gz8 gz9 (wz (Z.b2z kf)) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (ac_fr F + 160)) (wz (ac_fr F + 400)) (wz (ShadowA.shadow_of (ac_fr F))) (wz (ac_fr F + 256)) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) gz10 gz11 gz12 gz13) FR7 (wz AddrAU.f_inflateBack) fc7 None m7b (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 a0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 kf FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 LRL6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst jz1 jz2 SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res SZW7 gz0 gz1 gz2 gz7 gz8 gz9 gz10 gz11 gz12 gz13 m7a W7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b MI7b ST7b HP7b RT7b STK7b ROM7b SZI7b SWI7b INW7 INI7 GRS WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WSHZ WAW WAM WIH WR1 WR2 WWS WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW WIN7b NIB LTB BI7b ZSI7b ZST7b ZC7b CCX7b WLEN0 WBYTES WLEN Et5s TB1 TB2 TB3 TB4 TB5 TB6 TB7 SHB7b UAR7b SR1 SR2 FKS FKW FKI FPA7 FQ1 FQ2 FQ3 FQ4 FQ5 FQ8 FQ9 SPU BR7b INX7.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== inflateBack(st, ib_in, c, ib_out, c) (zib_libA_r2's zib_backA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2.zib_backA AI RESV zib_libA_r2
                (ac_L F) RNG7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s7) (ac_lb F ++ LA3 ++ NLk ++ LBL3) (ac_fk F)
                (LRA.bmapA (nbk ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3) (NLk ++ LBL3)) m7b FR7 fc7
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (ac_lo F) (ac_fr F + 256) Sst (A4 + 16) (ac_fr F + 400) (A1 + 16) (if kf then A1 + 16 else 0)
                (firstn 44 (skipn 12 jz1)) jz2 (wz 0)
                ist (zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5)) (negb kf) (if kf then inb else []) (kf, inb)
                {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}).
      all: try change @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength with @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength.
      1: exact BR7b.
      1: intros bq blq _ Eq; apply in_or_app; right; apply in_or_app; right;
         exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ Eq).
      1: exact HP7b.
      1: exact UAR7b.
      1: exact SHB7b.
      1: exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA3 (NLk ++ LBL3) 0 SMF0).
      1: exact MI7b.
      1: exact RT7b.
      1: exact ROM7b.
      1: rewrite SPU; exact STK7b.
      1: exact ALO.
      1: clear - ALO AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia.
      1: rewrite SPU; clear - ALS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A, ARM_STACK_A in *; lia.
      1: rewrite SPU; exact TOP.
      1: rewrite SPU; clear - A32; Z.div_mod_to_equations; lia.
      1: rewrite SPU; exact SZI7b.
      1: rewrite SPU; exact SWI7b.
      1: reflexivity.
      1: vm_compute; reflexivity.
      1: exact FRM7.
      1: exact ZSI7b.
      1: clear - SB3; lia.
      1: clear - FR8; Z.div_mod_to_equations; lia.
      1: exact ZST7b.
      1: clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA, A_V_OFF, A_V_SIZE in *; lia.
      1: clear - SB3; lia.
      1: left; rewrite ?SPU; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - SB4 SB5; lia.
      1: exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)); split; [exact INF7|];
         cbn [AB.ab_addr AB.ab_size]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - FSr; lia.
      1: destruct kf; cbn [negb]; split; intros HH; first [reflexivity | discriminate HH | (exfalso; clear - HH A1R; lia)].
      1: destruct kf; cbn [negb]; intros HH; [discriminate HH| reflexivity].
      1: destruct kf; cbn [negb]; intros HH; [reflexivity| discriminate HH].
      1: destruct kf; cbn [negb]; intros HH; [| discriminate HH]; split; [exact BI7b| clear - A1R; lia].
      1: { destruct kf; cbn [negb]; intros HH; [| discriminate HH]. intros L0.
           destruct (blk_allA _ _ _ _ m7b p1 A1 8208 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) HP7b INI7
                       ltac:(clear; lia) L0 ltac:(clear - NIB; lia)) as (I1 & I2 & I3 & I4 & _).
           split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
           exists (AB.mkABlock (AB.ABHeap p1) A1 8208). split; [exact INI7|]. cbn [AB.ab_addr AB.ab_size]. clear - NIB. lia. }
      1: destruct kf; [clear - NIB; lia| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (@nil Z)) with 0; lia].
      1: destruct kf; [exact INBB| constructor].
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ib_in_nA;
         try change @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength with @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength;
         destruct kf; cbn [fst snd];
         [| change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (@nil Z)) with 0]; clear - NIB; lia.
      1: cbn [snd]; clear - NIB; lia.
      1: rewrite Et5s; exact WIN7b.
      1: clear - WIH; lia.
      1: clear - WA16; Z.div_mod_to_equations; lia.
      1: exists (p4, A4, 32784); split; [apply in_or_app; right; apply in_or_app; left; exact INw3|];
         unfold ab3_addr, ab3_size, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; cbn [fst snd]; clear; lia.
      1: exact WSHZ.
      1: exact WAW.
      1: exact WAM.
      1: exact WIH.
      1: exact WS7.
      1: rewrite Et5s; exact WLEN.
      1: rewrite Et5s; exact WBYTES.
      1: exact WN7.
      1: exact SN7.
      1: exact CCX7b.
      1: clear - SB3; lia.
      1: clear - FR8; Z.div_mod_to_equations; lia.
      1: exact ZC7b.
      1: clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A, A_V_OFF, A_V_SIZE in *; lia.
      1: clear - SB3; lia.
      1: left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A; clear - SB4 SB5; lia.
      1: exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)); split; [exact INF7|];
         cbn [AB.ab_addr AB.ab_size]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A; clear - FSr; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_okA;
         try change @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength with @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength;
         cbn [fst snd ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h];
         split; [clear - NIB; lia|]; split; [exact INBB|];
         split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX; clear; lia|];
         split; [clear; lia|]; split; [left; reflexivity| unfold fnv_basis; clear; lia].
      1: cbn [snd]; exact BI7b.
      1: clear - A1R; lia.
      1: { cbn [snd]. intros L0.
           destruct (blk_allA _ _ _ _ m7b p1 A1 8208 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) HP7b INI7
                       ltac:(clear; lia) L0 ltac:(clear - NIB; lia)) as (I1 & I2 & I3 & I4 & _).
           split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
           exists (AB.mkABlock (AB.ABHeap p1) A1 8208). split; [exact INI7|]. cbn [AB.ab_addr AB.ab_size]. clear - NIB. lia. }
      1: right; rewrite ?SPU; cbn [snd]; clear - IBT NIB ALO; lia.
      1: cbn [snd]; clear - IBT NIB AH; lia.
      1: cbn [snd]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
         clear - IBK IBT NIB AH; lia.
      1: destruct kf;
           [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
             clear - IBK IBT NIB AH; lia
           | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
             change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (@nil Z)) with 0; clear; lia ].
      1: destruct kf; cbn [negb]; intros HH; [| discriminate HH]; split; [right; rewrite ?SPU; clear - IBT NIB ALO; lia| clear - IBT NIB AH; lia].
      1: cbn [ZArmsGen.ibo_calls ZArmsGen.ibo_total]; clear; lia.
      1: left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; clear - DFW FSr; lia.
      1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; clear - DFW FSr; lia.
      1: { intros a (b & blk & Hb & Eb & Hr). unfold LRA.inf_blksA in Hb. rewrite WBN in Hb. cbn in Hb.
           destruct Hb as [<-|[]]. rewrite EBS in Eb. injection Eb as Eb'. subst blk.
           unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
           unfold LRA.fp_strmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A.
           clear - Hr DFS DSW FSr. lia. }
      1: cbn [snd]; intros a Ha; apply INX7; clear - Ha NIB; lia.
      1: destruct kf; cbn [negb]; intros HH; [| discriminate HH]; intros a Ha; apply INX7; clear - Ha NIB; lia.
      1: cbn [snd]; intros _; apply INX7; clear; lia.
      1: destruct kf; cbn [negb]; intros HH; [| discriminate HH]; intros _; apply INX7; clear; lia.
      1: exact TB1.
      1: exact TB2.
      1: exact TB3.
      1: exact TB4.
      1: exact TB5.
      1: exact TB6.
      1: exact TB7.
      1: exact FQ1.
      1: exact FQ2.
      1: exact FQ3.
      1: exact FQ4.
      1: exact FQ5.
      1: exact FKR.
      1: clear - FKS ESS ESZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A in *; lia.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ8|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear; lia.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ9|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA;
         rewrite AM.nshz_val by (clear - FR0; lia); rewrite !AM.shadow_of_div; clear - FR0 FR8; Z.div_mod_to_equations; lia.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ8|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A; clear; lia.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FQ9|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A;
         rewrite AM.nshz_val by (clear - FR0; lia); rewrite !AM.shadow_of_div; clear - FR0 FR8; Z.div_mod_to_equations; lia.
      1: exact SR1.
      1: exact SR2.
      1: exact WR1.
      1: exact WR2.
      1: exact WWS.
      1: { cbn [snd]. intros L0.
           destruct (blk_allA _ _ _ _ m7b p1 A1 8208 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) HP7b INI7
                       ltac:(clear; lia) L0 ltac:(clear - NIB; lia)) as (_ & _ & _ & _ & I5 & I6 & I7 & _).
           exact (conj I5 (conj I6 I7)). }
      1: { destruct kf; cbn [negb]; intros HH; [| discriminate HH]. intros L0.
           destruct (blk_allA _ _ _ _ m7b p1 A1 8208 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) HP7b INI7
                       ltac:(clear; lia) L0 ltac:(clear - NIB; lia)) as (_ & _ & _ & _ & I5 & I6 & I7 & _).
           exact (conj I5 (conj I6 I7)). }
      1: exists cf, (ac_fr F), (AF.fk_fsize cf); split; [exact INFr|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - FSr; lia.
      1: exists cf, (ac_fr F), (AF.fk_fsize cf); split; [exact INFr|];
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A; clear - FSr; lia.
      1: clear - FKW; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; lia.
      1: cbn [snd]; intros L0; clear - FKI NIB L0; lia.
      1: destruct kf; cbn [negb]; intros HH; [| discriminate HH]; intros L0; clear - FKI NIB L0; lia. }
    exact (inf_back_AU_c07 F RNG d s s0 a0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 LRL6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 m7 nbk NLk ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 SZW7 m7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b ST7b HP7b INW7 INI7 GRS WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WIH WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW NIB LTB ZST7b CCX7b WLEN0 WLEN Et5s FKS FKW FKI FPA7 FQ1 FQ2 FQ3 FQ4 FQ8 FQ9 SPU).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c05 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (s0 a0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FP1 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FP3 : ExecF.rng RNG 65536 (AddrAU.seg3_hi - 65536)),
    forall (FP8 : ExecF.rng RNG (ac_fr F) 2048),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    forall (FV : Z.b2z (ArmKit25A.flagD d1).1 = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (INBB : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (BI4 : bytes_at psegs m4 (A1 + 16) (Stdio.to_bytes inb)),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q2 q3 : aptrA),
    forall (B2' B3' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(p4, A4, 32784); (q3, B3', 32784); (q2, B2', 16400); (p1, A1, 8208)]),
    forall (B4R : AB.ablk A4 (A4 + 32784) /\ A4 + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (MU6 : munch [(ac_fr F + 320, ac_fr F + 336)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MO6 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m6 c4 LA3 LBL3 errv3),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (REL6 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF6 : VmRepA.vm_wf d3),
    forall (CH6 : VmRepA.arena_chain psegs m6 (VmCells.mv_arena c4) (DState.d_arena d3) LA3),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m6),
    forall (HA6 : Z -> option Z),
    forall (TR6 : trepA m6 (DState.d_t d3) LA3 HA6 /\ forall i : nat, (i < 16)%nat -> LRA.slot_repA srep_defA srep_infA m6 (LRA.bmapA (DState.d_blocks d3) LBL3) HA6 LA3 (nth i (pws c4) 0) (nth i (DState.d_h d3) h_empty)),
    forall (LRL6 : LRA.lbl_relA (DState.d_blocks d3) LBL3),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SZ06 : StackA.stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SW6 : ShadowWrA.stk_shw psegs m6 (ac_sp F) ARM_STACK_A),
    forall (GLOB6 : glob_shzA m6),
    forall (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (ist : inflate_state),
    forall (zr : zstrm),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (FR7 : bvmap 5 word),
    forall (fc7 : bv 32),
    forall (m7 : mem),
    forall (nbk : list (N * (aptrA * Z))),
    forall (NLk : list ablk3),
    forall (FRM7 : frm0 fc7),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 (nbk ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (LRn : LibRepA.lbl_relA nbk NLk),
    forall (HP7 : AHEAPa (ac_L F) RNG7 (ModelA.psa_m s7) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (AEF7 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (ZP7 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ A_ibiwStmt.ibiwX (ac_fr F + 256) a -> m7 (wa a) = m6 (wa a) /\ (wview psegs m6 (wa a) <> None -> wview psegs m7 (wa a) <> None)),
    forall (RCR : - 2 ^ 31 <= Z_OK < 2 ^ 31),
    forall (PERMnb : Permutation.Permutation (map fst nbk) (LibRepA.inf_blksA ist)),
    forall (WS7 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN7 : is_wnext ist = 0),
    forall (SN7 : is_sane ist = 1),
    forall (Sst : Z),
    forall (jz1 jz2 : list byte),
    forall (BR7 : ZiBackStmtA.brep_infA m7 (LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) Sst (A4 + 16) ist),
    forall (SAP7 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (HA6x : Z -> option Z),
    forall (LX6 : LRA.librepAx srep_defA srep_infA trepA tfpA m6 d3 (pws c4) LA3 LBL3 HA6x),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (LA0x : list ablk3),
    forall (x2q x3q x4q : aptrA),
    forall (X2 X3 X4 : Z),
    forall (ELA6 : LA3 = LA0x ++ [(x4q, X4, 32784); (x3q, X3, 32784); (x2q, X2, 16400); (p1, A1, 8208)]),
    let res : InfBack.ib_result := if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (DState.d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) in
    let qc0 : list byte := firstn 8 jc in
    let qc4 : list byte := firstn 8 (skipn 32 (skipn 8 jc)) in
    forall (ZSo7 : ShadowA.shz0 psegs m7 (ac_fr F + 256) 112),
    forall (ZCo7 : ShadowA.shz0 psegs m7 (ac_fr F + 400) 48),
    forall (SZW7 : StackA.stk_shz0 psegs m7 (ac_sp F) 4096),
    forall (gz0 gz1 gz2 gz3 gz4 gz5 gz6 gz7 gz8 gz9 gz10 gz11 gz12 gz13 : word),
    forall (m7a : mem),
    let W7a : list (Z * Z) := [(ac_fr F + 408, ac_fr F + 408 + 32); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] in
    forall (MU7a : munch W7a m7 m7a),
    forall (WM7a : wmono psegs m7 m7a),
    forall (MI7a : mem_inv psegs m7a),
    forall (SZW7a : StackA.stk_shz0 psegs m7a (ac_sp F) 4096),
    forall (MAP7a : MemRel.mapped m7a (ac_sp F - 4096) 4096),
    forall (DW7a : forall A0 n0 : Z, A0 + n0 <= ac_fr F + 408 \/ ac_fr F + 440 <= A0 -> A0 + n0 <= ac_sp F - 4096 \/ ac_sp F <= A0 -> A0 + n0 <= (ac_sp F - 4096) / 8 + ShadowA.SHB \/ (ac_sp F - 4096) / 8 + ShadowA.SHB + 512 <= A0 -> disjoint_from W7a A0 n0),
    forall (DFR7 : forall A0 n0 : Z, ac_fr F <= A0 -> A0 + n0 <= ac_fr F + 1128 -> 0 <= n0 -> A0 + n0 <= ac_fr F + 408 \/ ac_fr F + 440 <= A0 -> disjoint_from W7a A0 n0),
    forall (S24a : rw_cells psegs m7a (ac_sp F + 24) [C8 (wz (ac_fr F + 400))]),
    forall (S72a : rw_cells psegs m7a (ac_sp F + 72) [C8 (wz (ac_fr F + 256))]),
    forall (S440a : rw_cells psegs m7a (ac_sp F + 440) [C8 (wz ASpFrame.A_SCI_BASE)]),
    forall (S472a : rw_cells psegs m7a (ac_sp F + 472) [C8 (wz ASpFrame.A_FNV_BASIS)]),
    forall (ivd : Z * Z),
    forall (ILd : ivd.1 <= A_DSLC_LO),
    forall (IHd : A_DSLC_HI <= ivd.2),
    forall (CINa : rw_cells psegs m7a AddrAU.d_sc_in [C8 (wz (A1 + 16))]),
    forall (CC7a : rw_cells psegs m7a (ac_fr F + 400) [C8 (wz (PSpFrame.zjunk qc0)); C4 (wz 0); C4 (wz 0); CB 24 (repeat (MemFill.ms_bb 0) 24); C8 (wz (PSpFrame.zjunk qc4))]),
    let k12 : list byte := firstn 12 jz1 in
    forall (STT7 : rw_cells psegs m7 (ac_fr F + 256 + Z.of_nat (cells_size [CB 12 (firstn 12 jz1)])) [CB 44 (firstn 44 (skipn 12 jz1)); C8 (wz Sst); C8 (wz AddrAU.f_fa_zalloc_hook); C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0); CB 24 jz2]),
    forall (ST12a : rw_cells psegs m7a (ac_fr F + 256) [C8 (wz (PSpFrame.zjunk (firstn 8 k12))); C4 (wz (PSpFrame.zjunk (skipn 8 k12)))]),
    ExecF.evtF psegs RNG7 (fun ms' : machine_state => ImplA.implMDA RNG7 (DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s res) zr)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if (ArmKit25A.flagD d1).1 then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))) (DState.sd_t d5 (zt_set_win (DState.d_t d5) (InfBack.ibr_win res)))) s7 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W24.AU_IB_RET_MSET2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) gz0 gz1 gz2 s0 (wz (ac_sp F)) (wz (ac_fr F + 408)) gz3 gz4 gz5 gz6 gz7 gz8 gz9 (wz (dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)))) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (ac_fr F + 160)) (wz (ac_fr F + 256)) (wz (ShadowA.shadow_of (ac_fr F))) (wz 1) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) gz10 gz11 gz12 gz13) FR7 (wz W24.AU_IB_RET_MSET2) fc7 None m7a (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP3 FP8 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc FR0 FR8 WM04 m5 MU5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 MU6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 HA6 TR6 LRL6 IB16 IB26 IB36 SZ06 SW6 GLOB6 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn HP7 SO7 AEF7 RT7 ST7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst jz1 jz2 BR7 SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 res qc0 qc4 ZSo7 ZCo7 SZW7 gz0 gz1 gz2 gz3 gz4 gz5 gz6 gz7 gz8 gz9 gz10 gz11 gz12 gz13 m7a W7a MU7a WM7a MI7a SZW7a MAP7a DW7a DFR7 S24a S72a S440a S472a ivd ILd IHd CINa CC7a k12 STT7 ST12a.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x2a88: c.in / in_n / h, the prefeed, st's next_in / avail_in; inflateBack (W24.au24_s6) ==== *)
    rewrite <- FV.
    eapply (W24.au24_s6 FR7 fc7 (ac_sp F) (V_A F) (ac_fr F) _ RNG7 m7a
              (Z.b2z (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
              (A1 + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_BASIS
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk qc0)) (wz 0)
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk qc4))
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 k12)))
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 k12)))
              (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 24)).
    1: destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)); [right| left]; reflexivity.
    1: clear - NR4 INBL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia.
    1: clear - ALO ALS AL; unfold ARM_STACK_A in *; lia.
    1: clear - AAB AB47; lia.
    1: clear - SB3; lia.
    1: clear - SB4 AH; lia.
    1: left; clear - SB4 SB5 SB6; lia.
    1-2: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE; lia.
    1: clear - A1R AH; lia.
    1: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_BASIS; lia.
    1: exact MI7a.
    1: exact S440a.
    1: rewrite SBI; exact CINa.
    1: exact S24a.
    1: exact S472a.
    1: exact S72a.
    1: exact CC7a.
    1: exact ST12a.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: rewrite SBI; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP3| clear; lia].
    1-3: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1-2: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP8| clear; lia].
    intros m7b MU7b WM7b MI7b CC7b ST7b.
    (* ==== what inflateBack (zib_backA) reads at m7b (11-15 A24A l.2356-2572) ==== *)
    assert (HP7a : AHEAPa (ac_L F) RNG7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s7)
                     (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7a).
    { apply (AMI.AI_frame AI _ _ _ _ m7 m7a _ HP7 MU7a WM7a). subst W7a.
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd].
      - right; left. exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)).
        split; [apply in_or_app; right; exact INFr|]. cbn [AB.ab_addr AB.ab_size]. clear - FSr. lia.
      - left; left. clear - ALO ALS AL AAB AB47. unfold ARM_STACK_A in *. lia.
      - right; right; left. rewrite NB5, SW5.
        clear - ALO ALS AL AAB AB47 S8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *. Z.div_mod_to_equations. lia. }
    assert (HP7b : AHEAPa (ac_L F) RNG7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s7)
                     (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7b).
    { apply (AMI.AI_frame AI _ _ _ _ m7a m7b _ HP7a MU7b WM7b).
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
        right; left; exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf));
        (split; [apply in_or_app; right; exact INFr| cbn [AB.ab_addr AB.ab_size]; clear - FSr; lia]). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP7 HP7b RT7)
      as RT7b.
    assert (STK7a : stk psegs m7a (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact ST7| exact MU7a| exact WM7a|]. intros x Hx.
      destruct (Z_lt_le_dec x (ac_sp F - 4096)) as [XL|XH].
      - left. subst W7a. cbn [outside]. rewrite NB5, SW5.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. clear - XL Hx ALO AL AAB AB47 SB4 SB5 SB6.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - right. assert (XR : 0 <= x < 2 ^ 64) by (clear - Hx AAB AB47 ALO AL; lia).
        assert (M5 : m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None).
        { apply MAP7a. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XR. clear - XH Hx. lia. }
        destruct (m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) as [b|]; [exists b; reflexivity| contradiction]. }
    assert (STK7b : stk psegs m7b (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK7a| exact MU7b| exact WM7b|]. cbn [disjoint_from].
      clear - SB4 SB5 SB6 ALS. unfold ARM_STACK_A in *. repeat split; try exact I; lia. }
    assert (ROM7b : forall x : word, AddrAU.seg0_lo <= bv_unsigned x < AddrAU.seg1_hi -> m7b x = None).
    { intros x Hx. destruct (m7b x) as [b|] eqn:E; [| reflexivity]. exfalso.
      pose proof (MI7b x b E) as R. rewrite p_ro_addr in R.
      destruct (Z.leb_spec0 AddrAU.img_lo (bv_unsigned x)) as [S1'|S1']; destruct (Z.ltb_spec0 (bv_unsigned x) AddrAU.seg2_lo) as [S2'|S2'];
        cbn in R; try discriminate R; clear - Hx S1' S2'; lia. }
    (* the shadow of a stack address or of an aci range: kept by inflateBackInit_ (aclient_addr's last case) *)
    assert (ZS67 : forall a', (ATOP <= a' < 2^47) \/ AB.in_ranges CI a' ->
              m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'))
              = m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'))
              /\ (wview psegs m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None ->
                  wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) <> None)).
    { intros a' Ha'.
      assert (A'R : 0 <= a' < 2^47).
      { destruct Ha' as [H|(iv & INiv & IVL & IVH)]; [clear - H AL; lia|].
        pose proof (AMI.AI_aci_img AI iv INiv) as I1. pose proof (AMI.AI_aci_lo AI iv INiv) as I2.
        unfold AB.AIMG_HI in I1. clear - IVL IVH I1 I2. lia. }
      assert (SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                   <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 2^44)
        by (rewrite AM.shadow_of_div; clear - A'R; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; Z.div_mod_to_equations; lia).
      apply ZP7; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SR; clear - SR; lia| |].
      - right; right; right. exists a'. split; [destruct Ha' as [H|H]; [left; exact H| right; left; exact H]|].
        rewrite AM.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
        rewrite Z.shiftr_div_pow2 by (clear - A'R; lia). change (2 ^ 3) with 8. clear. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA. intros [Hs|Hh].
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SR. clear - Hs SR FBr FSr.
          unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SR. clear - Hh SR. lia. }
    (* ---- inflateBack's stack (IB_STACK_A below sp): its shadow zero (m6's, kept; memset's window zero) and writable ---- *)
    assert (SZI7b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m7b (ac_sp F)
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ06, SZW7a |- *.
      assert (LOW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m7b
                      (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A - 4096)).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A
                      (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A - 4096)
                      ltac:(clear - AL ALO ALS; unfold ARM_STACK_A in *; lia)
                      ltac:(clear; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; lia)
                      ltac:(clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; lia)
                      ltac:(clear; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; lia)
                      ltac:(clear - AAB AB47; unfold ARM_STACK_A in *; lia) SZ06) as W0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in W0 |- *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bytes_at_agreeL; [exact W0|]. intros x Hx.
        rewrite repeat_length in Hx.
        assert (XR : ATOP / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x
                     < (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB).
        { rewrite AM.shadow_of_div in Hx.
          rewrite AM.nshz_val in Hx by (clear - ALO ALS AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *; lia).
          clear - Hx S8 ALO ALS AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *.
          Z.div_mod_to_equations. lia. }
        assert (XW : 0 <= x < 2^64) by (clear - XR AAB AB47 AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia).
        transitivity (m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)).
        - apply MU7b. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XW. cbn [outside].
          clear - XR FBr FSr AL AAB AB47. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
          repeat split; try exact I; Z.div_mod_to_equations; lia.
        - transitivity (m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)).
          + apply MU7a. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XW.
            eapply disjoint_outside; [apply (DW7a x 1)| clear; lia].
            * clear - XR FBr FSr AL AAB AB47. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. Z.div_mod_to_equations. lia.
            * left. clear - XR ALO ALS AL AAB AB47. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
              Z.div_mod_to_equations. lia.
            * left. clear - XR. lia.
          + assert (A8 : x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of
                               (8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)))
              by (rewrite AM.shadow_of_div; clear - XR; Z.div_mod_to_equations; lia).
            rewrite A8. refine (proj1 (ZS67 _ (or_introl _))).
            clear - XR AL AAB AB47 ALO ALS. pose proof (@ATOP_al16 rc) as AT16.
            unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
            Z.div_mod_to_equations. lia. }
      assert (HIGH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m7b (ac_sp F - 4096) 4096).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in SZW7a |- *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bytes_at_agreeL; [exact SZW7a|]. intros x Hx.
        rewrite repeat_length, NB5, SW5 in Hx.
        assert (XW : 0 <= x < 2^64) by (clear - Hx AAB AB47 ALO ALS AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia).
        apply MU7b. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XW. cbn [outside].
        clear - Hx FBr FSr AL ALO ALS AAB AB47. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, ARM_STACK_A in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      replace OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A
        with ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A - 4096) + 4096) by lia.
      replace (ac_sp F - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A - 4096 + 4096))
        with (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) by lia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
        [ clear - ALO ALS AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; lia | lia
        | clear - S8; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; Z.div_mod_to_equations; lia
        | clear - S8; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A; Z.div_mod_to_equations; lia
        | clear - AAB AB47; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *; lia | exact LOW |].
      replace (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A
               + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A - 4096))
        with (ac_sp F - 4096) by lia.
      exact HIGH. }
    assert (SWI7b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m7b (ac_sp F)
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A).
    { pose proof SW6 as (SV0 & SV1 & SV2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      assert (NBI : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz
                                (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A)
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) = 2128).
      { rewrite AM.nshz_val by (clear - ALO ALS AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *; lia).
        clear - S8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A. Z.div_mod_to_equations. lia. }
      assert (NBA : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) = 16384).
      { rewrite AM.nshz_val by (clear - ALO ALS AL; unfold ARM_STACK_A in *; lia).
        clear - S8. unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
      rewrite NBA in SV1, SV2. rewrite NBI.
      rewrite (AM.shadow_of_div (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A)).
      rewrite (AM.shadow_of_div (ac_sp F - ARM_STACK_A)) in SV0, SV1, SV2.
      split; [clear - S8 ALO AL ALS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A, ARM_STACK_A in *; Z.div_mod_to_equations; lia|].
      split; [clear - S8 AAB AB47; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A in *; Z.div_mod_to_equations; lia|].
      intros i Hi. apply WM7b. apply WM7a.
      assert (XR : ATOP / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                   <= (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8
                      + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + i
                   < ac_sp F / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB).
      { clear - Hi S8 ALO ALS AL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A, ARM_STACK_A in *.
        Z.div_mod_to_equations. lia. }
      assert (A8R : ATOP <= 8 * ((ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8
                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + i
                                 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) < 2^47).
      { clear - XR AAB AB47 S8. pose proof (@ATOP_al16 rc) as AT16.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia. }
      assert (A8 : (ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8
                   + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + i
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of
                       (8 * ((ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + i
                             - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)))
        by (rewrite AM.shadow_of_div; clear - XR; Z.div_mod_to_equations; lia).
      rewrite A8. apply (proj2 (ZS67 _ (or_introl A8R))). rewrite <- A8.
      replace ((ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8
               + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + i)
        with ((ac_sp F - ARM_STACK_A) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
              + ((ac_sp F - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A) / 8 + i
                 - (ac_sp F - ARM_STACK_A) / 8)) by lia.
      apply SV2. clear - Hi S8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_STACK_A, ARM_STACK_A.
      Z.div_mod_to_equations. lia. }
    assert (GS7b : glob_shzA m7b).
    { apply (GSF m6 m7b GLOB6). intros a Ha.
      destruct (ZS67 a (or_intror Ha)) as [E7 W7].
      assert (AR : 0 <= a < AddrAU.img_hi).
      { destruct Ha as (iv & INiv & IVL & IVH).
        pose proof (AMI.AI_aci_img AI iv INiv) as I1. pose proof (AMI.AI_aci_lo AI iv INiv) as I2.
        unfold AB.AIMG_HI in I1. clear - IVL IVH I1 I2. lia. }
      assert (SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                   <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + AddrAU.img_hi / 8 + 1)
        by (rewrite AM.shadow_of_div; clear - AR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; Z.div_mod_to_equations; lia).
      assert (XW : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a < 2^64)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SR; clear - SR; lia).
      assert (E7a : m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
                    = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))).
      { apply MU7a. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XW.
        eapply disjoint_outside; [apply (DW7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a) 1)| clear; lia].
        - clear - SR FBr FSr. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        - left. clear - SR ALO ALS AL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *. lia.
        - left. clear - SR ALO ALS AL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *.
          Z.div_mod_to_equations. lia. }
      assert (E7b : m7b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
                    = m7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))).
      { apply MU7b. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XW. cbn [outside].
        clear - SR FBr FSr. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. repeat split; try exact I; lia. }
      split; [rewrite E7b, E7a; exact E7| intros X; apply WM7b, WM7a, W7, X]. }
    (* ---- the blocks: the window's (sc_win), the input's (sc_in), the state's (the grant), the fake frame ---- *)
    assert (INW7 : In (AB.mkABlock (AB.ABHeap p4) A4 32784) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)).
    { apply in_or_app; left. change (AB.mkABlock (AB.ABHeap p4) A4 32784) with (to_ablock (p4, A4, 32784)).
      apply in_map. apply in_or_app; right. apply in_or_app; left. rewrite ELA. apply in_or_app; right. left; reflexivity. }
    assert (INI7 : In (AB.mkABlock (AB.ABHeap p1) A1 8208) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)).
    { apply in_or_app; left. change (AB.mkABlock (AB.ABHeap p1) A1 8208) with (to_ablock (p1, A1, 8208)).
      apply in_map. apply in_or_app; right. apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; right; left; reflexivity. }
    pose proof BR7 as (GRS & WBN & (bj0 & bj1 & bjp & bj3 & bj3' & bj4 & BSC7) & ALEN1 & ALEN2 & ALEN3 & BSZ7 & BAM & BIM & B16).
    pose proof GRS as ([[pS AS] nS] & EBS & ESS & ESZ). cbn [fst snd] in ESS, ESZ.
    assert (INS7 : In (AB.mkABlock (AB.ABHeap pS) AS nS) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F)).
    { apply in_or_app; left. change (AB.mkABlock (AB.ABHeap pS) AS nS) with (to_ablock (pS, AS, nS)).
      apply in_map. apply in_or_app; right. apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ EBS). }
    assert (INF7 : In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf))
                     (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F))
      by (apply in_or_app; right; exact INFr).
    pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INW7 INF7 ltac:(discriminate)) as DFW.
    pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INS7 INF7 ltac:(discriminate)) as DFS.
    pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INI7 INF7 ltac:(discriminate)) as DFI.
    cbn [AB.ab_addr AB.ab_size] in DFW, DFS, DFI.
    pose proof (AMI.AI_blocks_nodup AI _ _ _ _ _ HP7b) as ND7.
    assert (DIW : A1 + 8208 <= A4 \/ A4 + 32784 <= A1).
    { pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INI7 INW7
                    ltac:(intros E; apply (f_equal AB.ab_size) in E; cbn in E; discriminate E)) as DJ.
      cbn [AB.ab_addr AB.ab_size] in DJ. exact DJ. }
    assert (INw3 : In (p4, A4, 32784) LA3) by (rewrite ELA; apply in_or_app; right; left; reflexivity).
    assert (IN13 : In (p1, A1, 8208) LA3) by (rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (INSb : In (pS, AS, nS) (NLk ++ LBL3))
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ EBS).
    assert (DSW : AS + nS <= A4 \/ A4 + 32784 <= AS).
    { pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INS7 INW7
                    (fun E => lba_neqA F LA3 (NLk ++ LBL3) _ _ ND7 INw3 INSb (eq_sym E))) as DJ.
      cbn [AB.ab_addr AB.ab_size] in DJ. exact DJ. }
    assert (DSA : AS + nS <= A1 \/ A1 + 8208 <= AS).
    { pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP7b INS7 INI7
                    (fun E => lba_neqA F LA3 (NLk ++ LBL3) _ _ ND7 IN13 INSb (eq_sym E))) as DJ.
      cbn [AB.ab_addr AB.ab_size] in DJ. exact DJ. }
    destruct (blk_allA _ _ _ _ m7b p4 A4 32784 (A4 + 16) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A HP7b INW7
                ltac:(clear; lia) ltac:(clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; lia)
                ltac:(clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A; lia))
      as (WSHZ & WAW & WAM & WIH & WR1 & WR2 & WWS & WA16).
    pose proof (AM.blkA_range AI _ _ _ F LA3 (NLk ++ LBL3) m7b (p4, A4, 32784) HP7b
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INw3)) as (WBK & _ & WBT).
    pose proof (AM.blkA_range AI _ _ _ F LA3 (NLk ++ LBL3) m7b (p1, A1, 8208) HP7b
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact IN13)) as (IBK & _ & IBT).
    pose proof (AM.blkA_range AI _ _ _ F LA3 (NLk ++ LBL3) m7b (pS, AS, nS) HP7b
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact INSb)) as (SBKs & SN1 & SBT).
    unfold ab3_addr, ab3_size in WBK, WBT, IBK, IBT, SBKs, SN1, SBT. cbn [fst snd] in WBK, WBT, IBK, IBT, SBKs, SN1, SBT.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in WBK, IBK, SBKs.
    (* a heap range of the list misses memset's and au24_s6's windows (the frame; the stack; the stack's shadow) *)
    assert (DHP7 : forall A0 n0, 0 <= n0 ->
                   ((AddrAU.img_hi <= A0 /\ A0 + n0 <= (addr! AB.KLS))
                    \/ ((addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A0 /\ A0 + n0 <= ATOP)) ->
                   (A0 + n0 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A0) ->
                   disjoint_from W7a A0 n0 /\ disjoint_from [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)] A0 n0).
    { intros A0 n0 H0 H1 H2. split.
      - apply DW7a.
        + clear - H2 FSr. lia.
        + left. clear - H1 ALO ALS AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + clear - H1 ALO ALS AL AAB AB47. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. Z.div_mod_to_equations. lia.
      - cbn [disjoint_from]. clear - H2 FSr. repeat split; try exact I; lia. }
    assert (CSW : forall bs, Z.of_nat (cells_size [CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A) bs]) = 32768)
      by (intros bs; reflexivity).
    (* ---- the window's bytes (LIB's trep at m6: TREP_WIN_GET_A), carried to m7b ---- *)
    pose proof (TREP_WIN_GET_A m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3) LA3 HA6 LA0 p4 A4 (p3, A3, 32784) (p2, A2, 16400)
                  (p1, A1, 8208) (proj1 TR6) ELA) as WIN6.
    assert (WIN7 : rw_cells psegs m7 (A4 + 16)
                     [CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (arr_slice (zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)) 0
                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))]).
    { apply (rw_cells_keepA m6 m7); [| exact WIN6]. intros a Ha. rewrite CSW in Ha.
      apply ZP7; [clear - Ha WBK WBT AH; lia| |].
      - right; right; left. exists (AB.mkABlock (AB.ABHeap p4) A4 32784). split.
        + apply in_or_app; left. change (AB.mkABlock (AB.ABHeap p4) A4 32784) with (to_ablock (p4, A4, 32784)).
          apply in_map. apply in_or_app; right. apply in_or_app; left. exact INw3.
        + cbn [AB.ab_addr AB.ab_size]. clear - Ha. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA. intros [Hs|Hh].
        + clear - Ha Hs DFW FSr. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. clear - Ha Hh WBK. lia. }
    assert (WIN7b : rw_cells psegs m7b (A4 + 16)
                      [CB (Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (arr_slice (zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)) 0
                                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A))]).
    { destruct (DHP7 (A4 + 16) 32768 ltac:(clear; lia) ltac:(clear - WBK; lia) ltac:(clear - DFW; lia)) as [D1 D2].
      eapply rw_cells_transport; [| exact MU7b| exact WM7b| rewrite CSW; exact D2].
      eapply rw_cells_transport; [exact WIN7| exact MU7a| exact WM7a| rewrite CSW; exact D1]. }
    (* ---- the staged input at sc_in's buffer: the stage's (m4), carried to m7b ---- *)
    assert (NIB : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb <= 8192)
      by (clear - INBL NR4; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *; lia).
    assert (LTB : Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb))
                  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength;
          rewrite length_map; reflexivity).
    assert (BI5 : bytes_at psegs m5 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)).
    { eapply bytes_at_transport; [exact BI4| exact MU5|]. rewrite LTB. cbn [disjoint_from]. rewrite NB5, SW5.
      clear - NIB IBK IBT DFI FSr ALO ALS AL AAB AB47.
      unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (BI6 : bytes_at psegs m6 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)).
    { eapply bytes_at_transport; [exact BI5| exact MU6|]. rewrite LTB. cbn [disjoint_from].
      clear - NIB DFI FSr. repeat split; try exact I; lia. }
    assert (BI7 : bytes_at psegs m7 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bytes_at_agreeL; [exact BI6|]. intros x Hx. rewrite LTB in Hx.
      refine (proj1 (ZP7 x _ _ _)); [clear - Hx NIB IBK IBT AH; lia| |].
      - right; right; left. exists (AB.mkABlock (AB.ABHeap p1) A1 8208). split.
        + apply in_or_app; left. change (AB.mkABlock (AB.ABHeap p1) A1 8208) with (to_ablock (p1, A1, 8208)).
          apply in_map. apply in_or_app; right. apply in_or_app; left. exact IN13.
        + cbn [AB.ab_addr AB.ab_size]. clear - Hx NIB. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA. intros [Hs|Hh].
        + clear - Hx Hs NIB DFI FSr. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. clear - Hx Hh IBK. lia. }
    destruct (DHP7 (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb) ltac:(clear - NIB; lia)
                ltac:(clear - IBK NIB; lia) ltac:(clear - DFI NIB; lia)) as [DJ1 DJ2].
    assert (BI7b : bytes_at psegs m7b (A1 + 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)).
    { eapply bytes_at_transport; [| exact MU7b| rewrite LTB; exact DJ2].
      eapply bytes_at_transport; [exact BI7| exact MU7a| rewrite LTB; exact DJ1]. }
    (* ---- st at m7b: next_in / avail_in from au24_s6, the rest of it carried from m7 ---- *)
    match type of STT7 with rw_cells _ _ _ ?cs =>
      assert (STT7b : rw_cells psegs m7b (ac_fr F + 268) cs) end.
    { replace (ac_fr F + 268) with (ac_fr F + 256 + Z.of_nat (cells_size [CB 12 (firstn 12 jz1)])) by (cbn; lia).
      eapply rw_cells_transport; [| exact MU7b| exact WM7b|].
      - eapply rw_cells_transport; [exact STT7| exact MU7a| exact WM7a|]. cbn [cells_size csize Nat.add].
        apply DFR7; clear; lia.
      - cbn [disjoint_from cells_size csize Nat.add]. clear; repeat split; try exact I; lia. }
    assert (ZSI7b : rw_cells psegs m7b (ac_fr F + 256)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.zstrm_back_in_cellsA
                 (if fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1) then A1 + 16 else 0)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
                    (if fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1) then inb else []))
                 (firstn 44 (skipn 12 jz1)) Sst jz2)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.zstrm_back_in_cellsA.
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7b (ac_fr F + 256) [C8 _; C4 _] _)).
      split.
      - destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)); cbn [Z.b2z Z.eqb] in ST7b; exact ST7b.
      - cbn [cells_size csize Nat.add]. replace (ac_fr F + 256 + Z.of_nat 12) with (ac_fr F + 268) by lia. exact STT7b. }
    (* ---- st's and c's shadow (zero, the open pattern) at m7b ---- *)
    assert (DSH7 : forall k n0, 0 <= k -> k + n0 <= 56 -> 0 <= n0 ->
                   disjoint_from W7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + k) n0
                   /\ disjoint_from [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + k) n0).
    { intros k n0 H1 H2 H3. split.
      - apply DW7a.
        + clear - SB1 SB2 FBr FSr H1 H2. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + left. clear - SB2 ALO ALS AL H2. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + left. rewrite AM.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
          clear - SB4 SB5 SB6 H2. Z.div_mod_to_equations. lia.
      - cbn [disjoint_from]. clear - SB1 SB2 FBr FSr H1 H2.
        unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        repeat split; try exact I; lia. }
    assert (ZST7b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m7b (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in ZSo7 |- *.
      assert (NS : Z.of_nat (length (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_fr F + 256) 112))) = 14).
      { rewrite repeat_length, AM.nshz_val by (clear - FR0; lia). clear - FR8 FR0. Z.div_mod_to_equations. lia. }
      assert (SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F + 256)
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32)
        by (rewrite !AM.shadow_of_div; clear - FR8 FR0; Z.div_mod_to_equations; lia).
      destruct (DSH7 32 14 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as [D1 D2].
      eapply bytes_at_transport; [| exact MU7b| rewrite NS, SHS; exact D2].
      eapply bytes_at_transport; [exact ZSo7| exact MU7a| rewrite NS, SHS; exact D1]. }
    assert (ZC7b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m7b (ac_fr F + 400) 48).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in ZCo7 |- *.
      assert (NS : Z.of_nat (length (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_fr F + 400) 48))) = 6).
      { rewrite repeat_length, AM.nshz_val by (clear - FR0; lia). clear - FR8 FR0. Z.div_mod_to_equations. lia. }
      assert (SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F + 400)
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50)
        by (rewrite !AM.shadow_of_div; clear - FR8 FR0; Z.div_mod_to_equations; lia).
      destruct (DSH7 50 6 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as [D1 D2].
      eapply bytes_at_transport; [| exact MU7b| rewrite NS, SHS; exact D2].
      eapply bytes_at_transport; [exact ZCo7| exact MU7a| rewrite NS, SHS; exact D1]. }
    (* ---- c as inflateBack's ctx: (in, in_n, served = the prefeed, total 0, calls 0, stopped 0, pad 0, h = FNV basis) ---- *)
    assert (CCX7b : rw_cells psegs m7b (ac_fr F + 400)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA (A1 + 16)
                 (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1), inb)
                 {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}
                 (wz 0))).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast psegs);
        [exact CC7b| cbn; repeat split; try exact I| |reflexivity].
      assert (EZ24 : repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 24
                     = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz 0) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (wz 0)
                       ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (wz 0) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (wz 0))
        by (vm_compute; reflexivity).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ibctx_cellsA.
      cbn [cells_bytes cbytes app fst snd ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h].
      rewrite EZ24. rewrite <- !app_assoc.
      destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)); reflexivity. }
    (* ---- the window's length and bytes (the library's ztinv at m6); infback.c's tables (glob_shzA at m7b) ---- *)
    pose proof LX6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI6 & _).
    pose proof ZTI6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (WLEN0 & WBYTES) & _).
    assert (WLEN : arr_len (zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3))
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A) by (rewrite WLEN0; reflexivity).
    assert (Et5s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3)
      by (rewrite ED5; reflexivity).
    pose proof (IBTAB_A m7b MI7b GS7b) as (TB1 & TB2 & TB3 & TB4 & TB5 & TB6 & TB7).
    pose proof RT7b as (SHB7b & UAR7b & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in SHB7b, UAR7b.
    destruct (blk_allA _ _ _ _ m7b pS AS nS Sst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A HP7b INS7
                ltac:(clear - ESS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A in ESS; lia)
                ltac:(clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A; lia)
                ltac:(clear - ESZ; lia))
      as (_ & _ & _ & _ & SR1 & SR2 & _ & _).
    pose proof (HEAPFK _ _ _ _ _ pS AS nS HP7b INS7) as FKS.
    pose proof (HEAPFK _ _ _ _ _ p4 A4 32784 HP7b INW7) as FKW.
    pose proof (HEAPFK _ _ _ _ _ p1 A1 8208 HP7b INI7) as FKI.
    (* ---- the footprint at RNG7; the state's cells and shadow at m7b (brep_infA) ---- *)
    assert (FPA7 : fpA F RNG7) by exact (fpA_leA F _ _ LE7 (fpA_leA F _ _ LE4 FP)).
    pose proof FPA7 as (FQ1 & FQ2 & FQ3 & FQ4 & FQ5 & FQ6 & FQ7 & FQ8 & FQ9).
    assert (SPU : bv_unsigned (wz (ac_sp F)) = ac_sp F)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia);
          reflexivity).
    assert (DSHH : forall A0 n0, AddrAU.img_hi <= A0 -> A0 + n0 <= ATOP -> 0 <= n0 ->
                   disjoint_from W7a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A0)
                     (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz A0 n0))
                   /\ disjoint_from [(ac_fr F + 256, ac_fr F + 268); (ac_fr F + 400, ac_fr F + 448)]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of A0)
                        (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz A0 n0))).
    { intros A0 n0 H0 H1 H2.
      assert (NZ : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz A0 n0) <= n0 / 8 + 2).
      { clear - H0 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        destruct (Z_le_gt_dec ((A0 + n0 - 1) / 8 - A0 / 8 + 1) 0) as [L|L];
          [rewrite Z2Nat.nonpos by lia; Z.div_mod_to_equations; lia|].
        rewrite Z2Nat.id by lia. Z.div_mod_to_equations. lia. }
      rewrite (AM.shadow_of_div A0). split.
      - apply DW7a.
        + clear - H0 H1 H2 NZ FBr FSr AL. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
          Z.div_mod_to_equations. lia.
        + left. clear - H0 H1 H2 NZ ALO ALS AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
          Z.div_mod_to_equations. lia.
        + left. clear - H0 H1 H2 NZ ALO ALS AL. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
          Z.div_mod_to_equations. lia.
      - cbn [disjoint_from]. clear - H0 H1 H2 NZ FBr FSr AL.
        unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (BR7b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.brep_infA m7b
                     (LRA.bmapA (nbk ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3) (NLk ++ LBL3)) Sst (A4 + 16) ist).
    { split; [exact GRS|]. split; [exact WBN|]. split.
      { exists bj0, bj1, bjp, bj3, bj3', bj4.
        destruct (DHP7 Sst 7176 ltac:(clear; lia)
                    ltac:(clear - SBKs ESS ESZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A in *; lia)
                    ltac:(clear - DFS ESS ESZ; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A in *; lia)) as [D1 D2].
        assert (CS7 : Z.of_nat (cells_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.bstate_cellsA bj0 bj1 bjp bj3 bj3' bj4
                                              (A4 + 16) ist)) = 7176) by reflexivity.
        eapply rw_cells_transport; [| exact MU7b| exact WM7b| rewrite CS7; exact D2].
        eapply rw_cells_transport; [exact BSC7| exact MU7a| exact WM7a| rewrite CS7; exact D1]. }
      split; [exact ALEN1|]. split; [exact ALEN2|]. split; [exact ALEN3|].
      split.
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in BSZ7 |- *.
        destruct (DSHH Sst OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A
                    ltac:(clear - SBKs ESS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A in *; lia)
                    ltac:(clear - SBT ESS ESZ; lia) ltac:(clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ISTATE_SIZE_A; lia))
          as [D1 D2].
        eapply bytes_at_transport; [| exact MU7b| rewrite repeat_length; exact D2].
        eapply bytes_at_transport; [exact BSZ7| exact MU7a| rewrite repeat_length; exact D1]. }
      split; [exact BAM|]. split; [exact BIM| exact B16]. }
    (* ---- what inflateBack writes (zbXA) misses sc_in's block ---- *)
    assert (INX7 : forall a, A1 <= a < A1 + 8208 ->
                   ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.zbXA
                       (LRA.bmapA (nbk ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3) (NLk ++ LBL3))
                       (ac_fr F + 256) (ac_fr F + 400) (A4 + 16) ist a).
    { intros a Ha [Hs|[Hc|[Hw|(b & blk & Hb & Eb & Hr)]]].
      - unfold LRA.fp_strmA in Hs. clear - Ha Hs DFI FSr. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IBC_SIZE_A in Hc. clear - Ha Hc DFI FSr. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.WIN_A in Hw. clear - Ha Hw DIW. lia.
      - unfold LRA.inf_blksA in Hb. rewrite WBN in Hb. cbn in Hb. destruct Hb as [<-|[]].
        rewrite EBS in Eb. injection Eb as Eb'. subst blk. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        clear - Ha Hr DSA. lia. }
    set (kf := fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)) in *.
    exact (inf_back_AU_c06 F RNG d s s0 a0 s9 m AOK S1SP S1TOP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC FR0 FR8 WM04 m5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 LRL6 IB16 IB26 IB36 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn SO7 AEF7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst jz1 jz2 SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 SZW7 gz0 gz1 gz2 gz7 gz8 gz9 gz10 gz11 gz12 gz13 m7a MU7a WM7a SZW7a ivd ILd IHd m7b MU7b WM7b MI7b ST7b HP7b RT7b STK7b ROM7b SZI7b SWI7b INW7 INI7 GRS WBN ALEN1 ALEN2 ALEN3 BIM B16 pS AS nS EBS ESS ESZ INS7 INF7 DFW DFS DFI ND7 DIW INw3 DSW DSA WSHZ WAW WAM WIH WR1 WR2 WWS WA16 WBK WBT IBK IBT SBKs SN1 SBT CSW WIN7b NIB LTB BI7b ZSI7b ZST7b ZC7b CCX7b WLEN0 WBYTES WLEN Et5s TB1 TB2 TB3 TB4 TB5 TB6 TB7 SHB7b UAR7b SR1 SR2 FKS FKW FKI FPA7 FQ1 FQ2 FQ3 FQ4 FQ5 FQ8 FQ9 SPU BR7b INX7).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c04 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (t1 s0 a0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FP1 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FP3 : ExecF.rng RNG 65536 (AddrAU.seg3_hi - 65536)),
    forall (FP8 : ExecF.rng RNG (ac_fr F) 2048),
    forall (FP9 : ExecF.rng RNG (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (r : Z),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    forall (FV : Z.b2z (ArmKit25A.flagD d1).1 = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (SL16 : rw_cells psegs m (ac_s1 F + 16) [C8 (wz (ac_fr F + 408))]),
    forall (SL24 : rw_cells psegs m (ac_s1 F + 24) [C8 (wz (ac_fr F + 400))]),
    forall (SL72 : rw_cells psegs m (ac_s1 F + 72) [C8 (wz (ac_fr F + 256))]),
    forall (SL440 : rw_cells psegs m (ac_s1 F + 440) [C8 (wz ASpFrame.A_SCI_BASE)]),
    forall (SL472 : rw_cells psegs m (ac_s1 F + 472) [C8 (wz ASpFrame.A_FNV_BASIS)]),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 : list byte),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (INBB : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (BI4 : bytes_at psegs m4 (A1 + 16) (Stdio.to_bytes inb)),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (WM04 : wmono psegs m m4),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (m45 : mem),
    forall (WMa5 : wmono psegs m4 m45),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1' B2' B3' B4' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(q4, B4', 32784); (q3, B3', 32784); (q2, B2', 16400); (q1, B1', 8208)]),
    forall (B4R : AB.ablk B4' (B4' + 32784) /\ B4' + 32784 <= ATOP),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (m6 : mem),
    forall (MU6 : munch [(ac_fr F + 320, ac_fr F + 336)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MO6 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m6 c4 LA3 LBL3 errv3),
    forall (PF06 : presFA AI F (winA24 F) m m6),
    forall (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (REL6 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d3 c4),
    forall (WF6 : VmRepA.vm_wf d3),
    forall (CH6 : VmRepA.arena_chain psegs m6 (VmCells.mv_arena c4) (DState.d_arena d3) LA3),
    forall (SCR6 : scratch_okA m6 d3 LA3),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m6),
    forall (HA6 : Z -> option Z),
    forall (TR6 : trepA m6 (DState.d_t d3) LA3 HA6 /\ forall i : nat, (i < 16)%nat -> LRA.slot_repA srep_defA srep_infA m6 (LRA.bmapA (DState.d_blocks d3) LBL3) HA6 LA3 (nth i (pws c4) 0) (nth i (DState.d_h d3) h_empty)),
    forall (LRL6 : LRA.lbl_relA (DState.d_blocks d3) LBL3),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB36 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SZ06 : StackA.stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SW6 : ShadowWrA.stk_shw psegs m6 (ac_sp F) ARM_STACK_A),
    forall (GLOB6 : glob_shzA m6),
    forall (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA),
    forall (EWB : Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8 = 8 + Z.of_N (AH.choiceDA 8 d).1),
    forall (WB8 : 8 <= 8 + Z.of_N (AH.choiceDA 8 d).1 <= 15),
    forall (EN1 : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EO1 : DState.d_out_bytes d1 = DState.d_out_bytes d),
    forall (EO2 : DState.d_out_bytes d2 = DState.d_out_bytes d1),
    forall (EO3 : DState.d_out_bytes d3 = DState.d_out_bytes d2),
    forall (EN1' : DState.d_alloc_n d1 = DState.d_alloc_n d),
    forall (EN2 : DState.d_alloc_n d2 = DState.d_alloc_n d1),
    forall (EN3 : DState.d_alloc_n d3 = DState.d_alloc_n d2),
    forall (RMA : DState.d_alloc_n d + ArmSpecA.ARM_TICKS_MAX < 2 ^ 31),
    forall (os : option inflate_state),
    forall (zr : zstrm),
    forall (rcv : Z),
    forall (d5 : DS),
    forall (s7 : ModelA.PStateA),
    forall (RNG7 : ExecF.footprint),
    forall (LE7 : ITreeAU2.fp_le RNG4 RNG7),
    forall (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : word),
    forall (FR7 : bvmap 5 word),
    forall (fc7 : bv 32),
    forall (m7 : mem),
    forall (nbk : list (N * (aptrA * Z))),
    forall (NLk : list ablk3),
    forall (FRM7 : frm0 fc7),
    forall (ED5 : d5 = DState.sd_alloc_n (DState.sd_blocks d3 (nbk ++ DState.d_blocks d3)) (DState.d_alloc_n d5)),
    forall (AN5 : DState.d_alloc_n d3 <= DState.d_alloc_n d5 <= DState.d_alloc_n d3 + 1),
    forall (LRn : LibRepA.lbl_relA nbk NLk),
    forall (HP7 : AHEAPa (ac_L F) RNG7 (ModelA.psa_m s7) (map to_ablock (ac_lb F ++ LA3 ++ NLk ++ LBL3) ++ ac_fk F) m7),
    forall (SO7 : ModelA.psa_so s7 = ModelA.psa_so s),
    forall (AEF7 : VmRepA.aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (MI7 : mem_inv psegs m7),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (SZ7 : StackA.stk_shz0 psegs m7 (ac_sp F) A_ibiwStmt.IBIW_STACK_A),
    forall (ZP7 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) (ac_sp F) a -> ~ A_ibiwStmt.ibiwX (ac_fr F + 256) a -> m7 (wa a) = m6 (wa a) /\ (wview psegs m6 (wa a) <> None -> wview psegs m7 (wa a) <> None)),
    forall (RCR : - 2 ^ 31 <= rcv < 2 ^ 31),
    forall (OS : match os with | Some ist => rcv = Z_OK /\ Permutation.Permutation (map fst nbk) (LibRepA.inf_blksA ist) /\ 0 < is_wsize ist <= ZiBackStmtA.WIN_A /\ is_wnext ist = 0 /\ is_sane ist = 1 /\ exists (S : Z) (j1 j2 : list byte), ZiBackStmtA.brep_infA m7 (LibRepA.bmapA (nbk ++ DState.d_blocks d3) (NLk ++ LBL3)) S (B4' + 16) ist /\ rw_cells psegs m7 (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA j1 S j2) /\ (S + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 \/ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= S) | None => rcv <> Z_OK /\ nbk = [] /\ NLk = [] /\ rw_cells psegs m7 (ac_fr F + 256) A_i2wStmt.fresh_zstreamA end),
    forall (HA6x : Z -> option Z),
    forall (LX6 : LRA.librepAx srep_defA srep_infA trepA tfpA m6 d3 (pws c4) LA3 LBL3 HA6x),
    forall (MPH67 : forall x : word, ac_fr F + 256 <= bv_unsigned x < ac_fr F + 368 -> m6 x <> None),
    forall (CC7 : rw_cells psegs m7 (ac_fr F + 400) [CB 48 jc]),
    forall (BST7 : rw_cells psegs m7 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (WB7 : wr_at psegs m7 (ShadowA.shadow_of (ac_fr F) + 4) 56),
    ImplA.implMDA RNG7 (match (os, zr, rcv, d5).1 with | (Some st, z0, rc0) => if negb (rc0 =? Z_OK) then DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) else DslMonad.bindD DslPrimD.tget (fun t7 : zt => DslMonad.bindD (DslPrimD.tput (zt_set_win t7 (InfBack.ibr_win (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))))) (fun _ : unit => DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) z0)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength (inb, d3).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if (ArmKit25A.flagD d1).1 then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))))) | (None, _, rc0) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) end (os, zr, rcv, d5).2) s7 (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms') (MS (mkR (wz W24.AU_IB_RET_INIT) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) u0 u1 u2 s0 (wz (ac_sp F)) (wz rcv) u3 u4 u5 u6 u7 u8 u9 (wz (dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)))) (wz (Prelim.zlength inb)) (wz (8 + Z.of_N (AH.choiceDA 8 d).1)) (wz (ac_fr F + 160)) (wz (ac_fr F + 256)) (wz (ShadowA.shadow_of (ac_fr F))) (wz 1) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) u10 u11 u12 u13) FR7 (wz W24.AU_IB_RET_INIT) fc7 None m7 (seg_rom psegs)).
  Proof.
    intros F RNG d s t1 s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP3 FP8 FP9 SB0 SBB EBND m1 WM1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 c3 ED1 FV WM13 LA3 LBL3 errv3 SL16 SL24 SL72 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc FR0 FR8 WM04 m5 MU5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q1 q2 q3 q4 B1' B2' B3' B4' ELA5 B4R FRB m6 MU6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 SCR6 HP6 HA6 TR6 LRL6 IB16 IB26 IB36 SZ06 SW6 GLOB6 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA os zr rcv d5 s7 RNG7 LE7 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn HP7 SO7 AEF7 MI7 RT7 ST7 SZ7 ZP7 RCR OS HA6x LX6 MPH67 CC7 BST7 WB7.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct os as [ist|].
    2: { (* ======== os = None: the init failed; no grant, st still fresh; the note; DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & -> & FRZ7). cbn [app] in ED5, HP7.
      assert (EQ5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d3
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d3)
        by (rewrite ED5; repeat split; reflexivity).
      destruct EQ5 as (Eh5 & Et5 & Eb5 & Ea5 & Ep5 & Ec5 & Epc5 & Efe5 & Eob5).
      assert (REL5' : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d5 c4) by (rewrite ED5; exact REL6).
      pose proof (VmRepA.vw_alloc_n _ WF6) as XA6.
      assert (WF5' : VmRepA.vm_wf d5).
      { rewrite ED5. destruct WF6; constructor; cbn; try assumption.
        clear - EN3 EN2 EN1 RMA AN5 XA6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia. }
      assert (DI5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d5).
      { rewrite ED5. destruct DI3 as [DW DL DAr DH0 DHB [DFI DND]]. constructor; cbn; try assumption.
        - destruct DW; constructor; cbn; try assumption.
          clear - EN3 EN2 EN1 RMA AN5 XA6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia.
        - split; [| exact DND]. eapply Forall_impl; [| exact DFI]. cbn. intros x Hx. clear - Hx AN5. lia. }
      (* ---- LIB at m7 (librepAx's own footprint: the hooks' counters and st are outside it) ---- *)
      assert (KP7 : LRA.keepsA m6 m7 (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.lib_fpA tfpA d3 (pws c4) LA3 LBL3 HA6x a
                                                /\ ~ False)).
      { eapply (libkeepA F LA3 LBL3 (ac_sp F) m6 m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX (ac_fr F + 256))
                  (fun _ => False) d3 (pws c4) HA6x);
          [ exact AOKs | exact HP6 | exact ZP7 | | exact HP7 | intros x Hx; exact Hx | exact LX6 ].
        intros a [Hs|Hh]; [right; right; unfold LRA.fp_strmA in Hs; clear - Hs FSr; lia| left; exact Hh]. }
      assert (LX7 : LRA.librepAx srep_defA srep_infA trepA tfpA m7 d3 (pws c4) LA3 LBL3 HA6x).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.librepAx_keepA srep_defA srep_infA trepA tfpA).
        all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact TAR | exact AI | exact LX6
                   | (intros a Ha HL; exact (KP7 a Ha (conj HL (fun X => X)))) ]. }
      assert (LR7 : LIB m7 d5 (pws c4) LA3 LBL3).
      { exists HA6x. apply (LVM HA6x m7 d3 d5 (pws c4) LA3 LBL3 LX7); [exact Eh5| exact Et5| exact Eb5| exact Ea5]. }
      assert (ARB5 : AM.arena_blocks_ofA d5 LA3).
      { pose proof (AM.arena_chain_blocks_ofA _ _ _ _ CH6) as X. unfold AM.arena_blocks_ofA in *. rewrite Ea5. exact X. }
      (* ---- the opened invariant at m7 (close_callA24: X = the hooks' counters, [l, h) = st) ---- *)
      destruct (close_callA24 F RNG4 RNG7 d3 d5 s s7 m6 m7 c4 LA3 LBL3 [] errv3 (ac_sp F)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA (ac_fr F + 256) (ac_fr F + 368))
        as [MO7 PF67].
      1: exact AOK.
      1: exact MO6.
      1-2: clear - ALS; unfold ARM_STACK_A in *; lia.
      1: exact LE7.
      1-3: clear; lia.
      1: { intros y Hy. left. exact Hy. }
      1: { intros x Hx. split; [exact (MPH67 x Hx)|].
           refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m7 _ _ FRZ7 _ x _);
             [clear - SB3; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA; cbn; lia]. }
      1: { intros a Ha HC HX HF. apply ZP7; [exact Ha| exact HC|].
           intros [Hs|Hh]; [apply HF; unfold LRA.fp_strmA in Hs; clear - Hs; lia| exact (HX Hh)]. }
      1: { intros a Ha. right; left; exact Ha. }
      1: { intros a Ha. right; exact Ha. }
      all: try first [ exact HP7 | exact SO7 | exact AEF7 | exact MI7 | exact RT7 | exact ST7 | exact REL5' | exact WF5'
                     | exact Ea5 | exact Et5 | exact Ep5 | exact Ec5 | exact LR7 | exact ARB5 ].
      cbn [fst]. cbv iota.
      (* ==== + 0x111c: rc <> 0 -> dsl_note(V, "inf_back init wb=%d rc=%d\n", wb, rc) (W24.au24_s5) ==== *)
      assert (PF07 : presFA AI F (winA24 F) m m7)
        by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF06| exact PF67]).
      pose proof (slot_carryA F m m7 16 _ AOK S1SP PF07 ltac:(lia) SL16) as S16. rewrite S1SP in S16.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (W24.au24_s5 FR7 fc7 (ac_sp F) (V_A F) (ac_fr F) _ RNG7 m7 (8 + Z.of_N (fst (AH.choiceDA 8 d))) rcv).
      1: clear - WB8; lia.
      1: exact RCR.
      1: clear - ALO ALS AL; unfold ARM_STACK_A in *; lia.
      1: clear - AAB AB47; lia.
      1: clear - SB3; lia.
      1: clear - SB4 AH; lia.
      1: exact MI7.
      1: exact S16.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
      2: { intros RZ. exfalso. apply RCN. rewrite RZ. reflexivity. }
      intros RNZ. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== note ;; ret DSL_LIBERR (the AU site note_siteA_r2) ==== *)
      assert (MC7 : MemInvAc LIB hp AI glob_shzA F RNG7 d5 s7 m7 c4)
        by (apply (proj2 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG7 d5 s7 m7 c4)); exists LA3, LBL3, errv3; exact MO7).
      assert (FPR7 : fpA F RNG7) by exact (fpA_leA F _ _ LE7 (fpA_leA F _ _ LE4 FP)).
      assert (OB5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d5 + 239 < 2^63).
      { rewrite Eob5, EO3, EO2, EO1. pose proof RM as (_ & _ & ROB). clear - ROB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *. lia. }
      apply AH.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (note_siteA_r2 F RNG7 d5 s7 m7 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_init_wb
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_init_line (8 + Z.of_N (fst (AH.choiceDA 8 d))) rcv)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (8 + Z.of_N (fst (AH.choiceDA 8 d)));
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                  W24.AU_FMT_IB_INIT (ac_sp F) []).
        1: exact AOKs.
        1: exact FPR7.
        1: exact MC7.
        1: exact SMF0.
        1: exact SMF3.
        1: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A; lia.
        1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear; lia.
        1: clear - A32; Z.div_mod_to_equations; lia.
        1: cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
           clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia.
        1: vm_compute; reflexivity.
        1: { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
             rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
             rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A24_lib.mod64_mod32CT.
             split; [split; [clear - WB8; lia| reflexivity]|]. split; [split; [exact RCR| reflexivity]| exact I]. }
        1: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_init_line, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.nl;
           apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlines_IB.zline_ib_init; clear - WB8 RCR; lia.
        1: vm_compute; reflexivity.
        1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_init_line_len.
        1: apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_init_line_bytes.
        1: exact OB5.
        1: exact FRM7. }
      cbv beta. intros [un8 d8] s8 RNG8 ms8 [FK78 PO8].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO8.
      destruct PO8 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FRm8 & fc8 & m8
                       & -> & FRM8 & ED8 & MC8 & PF78 & MU8 & WM8 & KS8).
      cbn [snd] in ED8, MC8.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_NOTE0)
        by (clear; unfold W24.AU_IB_RET_NOTE0; cbn; lia).
      (* ==== ret DSL_LIBERR ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. cbv beta. cbn [fst snd].
      (* ---- the D-state frame d -> d8 (ArmKit25A.mf: the read, the flag, stage, the init's tick, the note) ---- *)
      assert (LE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d)
        by (pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_cur _
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)) as (_ & LEc & _); exact LEc).
      assert (MF01 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d d1)
        by (rewrite ED1; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf _ _
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep d) LE0)).
      assert (MF12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d1 d2)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_mf d1
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF01)).
      pose proof (mf_of_mfA _ _ _ MF3) as MF23.
      assert (MF35 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d3 d5).
      { rewrite ED5. apply mf_alloc_stepA; [clear - AN5; lia| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF23)]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_A24_lib.ib_init_line_len (8 + Z.of_N (fst (AH.choiceDA 8 d))) rcv) as LL8.
      assert (MF58 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 1 d5 d8).
      { rewrite ED8, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf;
          [clear - LL8; lia| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF35)]. }
      assert (AFR8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d8).
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_arm_frame 2);
          [| clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX; lia].
        change 2 with (0 + (0 + (0 + (1 + 1)))).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d1; [exact MF01| | clear; lia| clear; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d2; [exact MF12| | clear; lia| clear; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d3; [exact MF23| | clear; lia| clear; lia].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans with d5; [exact MF35| exact MF58| clear; lia| clear; lia]. }
      assert (DI8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d8).
      { rewrite ED8, vnote_dA_eq. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv;
          [clear - LL8; lia| exact OB5| exact DI5]. }
      (* ---- the footprint ---- *)
      assert (FPA8 : fpA F RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG7 RNG8 RNG7 d5 s7 m7 c4
                    AOKs MC7 FK78 FPR7).
      assert (FK8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE7 FK78)).
      (* ---- the machine at m8: the invariant's mem_inv; st, c and the band's open shadow across the note (presFA over V's
              window: fake-frame bytes outside V and their shadow) ---- *)
      destruct (proj1 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 s8 m8 _) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      assert (PF08 : presFA AI F (winA24 F) m m8).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF07|].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PF78].
        intros x X. left. exact X. }
      assert (NWV : forall x, ac_fr F + 256 <= x < ac_fr F + 448 -> ~ winVA F x)
        by (intros x Hx; unfold winVA, V_A, A_V_OFF; clear - Hx; lia).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_forget psegs m7 _ _ FRZ7) as (jst7 & ST7c).
      change (cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA) with 112%nat in ST7c.
      assert (ST8 : rw_cells psegs m8 (ac_fr F + 256) [CB 112 jst7]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF78| |exact ST7c].
        intros a Ha. cbn [cells_size csize] in Ha.
        right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
        split; [clear - Ha FSr; lia| apply NWV; clear - Ha; lia]. }
      assert (CC8 : rw_cells psegs m8 (ac_fr F + 400) [CB 48 jc]).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF78| |exact CC7].
        intros a Ha. cbn [cells_size csize] in Ha.
        right; right; left. eexists; split; [exact INFr|]. cbn [AB.ab_addr AB.ab_size].
        split; [clear - Ha FSr; lia| apply NWV; clear - Ha; lia]. }
      assert (BST8 : rw_cells psegs m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.rw_cells_presFA AI); [exact PF78| |exact BST7].
        intros a Ha. change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24 in Ha.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.aclient_shadow_fk AI F (winVA F) _ (ac_fr F + 256) 192 a INFr);
          cbn [AB.ab_addr AB.ab_size];
          [ clear; lia | clear - FSr; lia | clear - F8r; Z.div_mod_to_equations; lia | clear; lia | clear - SB3; lia
          | intros x Hx; apply NWV; clear - Hx; lia |].
        rewrite AM.nshz_val by (clear - SB3; lia). rewrite !AM.shadow_of_div in Ha |- *. clear - Ha F8r. Z.div_mod_to_equations. lia. }
      (* ==== + 0x113c: s4 = 1 ; j + 0x358c ; s6 = s9 (W24.au24_s5f) ; the exit (exitA24) ==== *)
      change DSL_LIBERR with (Z.min 1 2).
      eapply (W24.au24_s5f FRm8 fc8 (ac_sp F) (V_A F) (ac_fr F) _ RNG8 m8).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (exitA24 F RNG RNG8 d d8 m m8 s8 _ 1 jst7 jc).
      1: exact AOK.
      1: exact S1SP.
      1: exact S1TOP.
      1: exact NOK.
      1: exact NLE.
      1: exact NSK.
      1: clear; lia.
      1: exact PSL.
      1: exact PSC.
      1: exact PF08.
      1: exact MC8.
      1: exact FPA8.
      1: exact FK8.
      1: exact ST8.
      1: exact CC8.
      1: exact BST8.
      1: exact MI8.
      1: exact DI8.
      1: exact AFR8.
      1: exact FRM8. }
    (* ======== os = Some ist: rc = Z_OK; memset(c + 8, 0, 32), the ctx (au24_s6), inflateBack, inflateBackEnd, the two
                notes (11-15 A24A l.2124-3325) ======== *)
    destruct OS as (RZ & PERMnb & WS7 & WN7 & SN7 & Sst & jz1 & jz2 & BR7 & ZB7 & SAP7).
    subst rcv. cbn [fst]. cbv iota. rewrite Z.eqb_refl. cbn [negb]. cbv iota.
    (* ---- the scratch blocks: the stage's (m3) are inflateBackInit_'s (m5) and m6's ---- *)
    destruct (tail4_eqA _ _ _ _ _ _ _ _ _ _ (eq_trans (eq_sym ELA) ELA5)) as (EB4 & _ & _ & EB1).
    injection EB4 as Ep4s EA4s. injection EB1 as Ep1s EA1s. subst q4 B4' q1 B1'.
    pose proof SCR6 as (_ & _ & _ & _ & LA0x & x1q & x2q & x3q & x4q & X1 & X2 & X3 & X4 & y1q & y2q & y3q & ELA6 & CIN6 & _).
    destruct (tail4_eqA _ _ _ _ _ _ _ _ _ _ (eq_trans (eq_sym ELA) ELA6)) as (_ & _ & _ & EB1x).
    injection EB1x as Ep1x EA1x. subst x1q X1.
    (* ---- t1 <- zget ; let res := inflateBack_m .. ; zput (zt_set_win t1 (ibr_win res)) ---- *)
    eapply (implMDA_bind_evalAU RNG7 _ _ d5 _ _ s7); [reflexivity|]. cbv beta zeta.
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.ibr_win ?r] => set (res := r) end.
    eapply (implMDA_bind_evalAU RNG7 _ _ d5 _ _ s7); [reflexivity|]. cbv beta.
    (* ==== the machine from + 0x111c: rc = 0 -> __asan_memset(c + 8, 0, 32) (W24.au24_s5) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    assert (NXI7 : forall a, ac_sp F <= a < ac_sp F + 536 -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX (ac_fr F + 256) a).
    { intros a Ha. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA.
      intros [Hs|Hh]; [clear - Ha Hs SB4 SB5 SB6; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh.
      clear - Ha Hh SB3 SB4 SB5 SB6. lia. }
    assert (SLK7 : forall k v, (0 <= k /\ k + 8 <= 112 \/ 176 <= k /\ k + 8 <= 232 \/ 240 <= k /\ k + 8 <= 360 \/ 368 <= k /\ k + 8 <= 504) ->
                   rw_cells psegs m (ac_s1 F + k) [C8 v] -> rw_cells psegs m7 (ac_sp F + k) [C8 v]).
    { intros k v K C. pose proof (slot_carryA F m m6 k v AOK S1SP PF06 K C) as C6. rewrite S1SP in C6.
      eapply (stk_keepA F m6 m7 _ _ _ _ AOK ZP7 NXI7); [clear - K; lia| cbn [cells_size csize]; clear - K; lia| exact C6]. }
    pose proof (SLK7 16 _ ltac:(clear; lia) SL16) as S16s.
    pose proof (SLK7 24 _ ltac:(clear; lia) SL24) as S24s.
    pose proof (SLK7 72 _ ltac:(clear; lia) SL72) as S72s.
    pose proof (SLK7 440 _ ltac:(clear; lia) SL440) as S440s.
    pose proof (SLK7 472 _ ltac:(clear; lia) SL472) as S472s.
    eapply (W24.au24_s5 FR7 fc7 (ac_sp F) (V_A F) (ac_fr F) _ RNG7 m7 (8 + Z.of_N (fst (AH.choiceDA 8 d))) Z_OK).
    1: clear - WB8; lia.
    1: exact RCR.
    1: clear - ALO ALS AL; unfold ARM_STACK_A in *; lia.
    1: clear - AAB AB47; lia.
    1: clear - SB3; lia.
    1: clear - SB4 AH; lia.
    1: exact MI7.
    1: exact S16s.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: { intros RNZ. exfalso. apply RNZ. reflexivity. }
    intros _.
    (* ---- memset's window c + 8 .. c + 40: c's middle 32 bytes; their shadow zero (the open pattern) and writable ---- *)
    pose proof (rw_cells_split_CB psegs m7 (ac_fr F + 400) [] 48 jc [] [8%nat; 32%nat; 8%nat] CC7 eq_refl) as CC3.
    cbn [app mk_CB_cells] in CC3.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 _ [CB 8 _] _) CC3)) as C0.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 _ [CB 8 _] _) CC3)) as CR.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 _ [CB 32 _] _) CR)) as CM.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 _ [CB 32 _] _) CR)) as C40.
    clear CR CC3.
    match type of CM with rw_cells _ _ ?a _ => replace a with (ac_fr F + 408) in CM by (cbn; lia) end.
    match type of C40 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 440) in C40 by (cbn; lia) end.
    match type of C0 with rw_cells _ _ _ [CB 8 ?j] => set (qc0 := j) in C0 end.
    match type of CM with rw_cells _ _ _ [CB 32 ?j] => set (qcm := j) in CM end.
    match type of C40 with rw_cells _ _ _ [CB 8 ?j] => set (qc4 := j) in C40 end.
    destruct (ib_shz_openA m7 (ac_fr F) BST7 FR0 FR8) as (ZSo7 & ZCo7).
    assert (ZC8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m7 (ac_fr F + 408) 32).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0_shz psegs); [clear - FR0; lia| clear; lia|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact ZCo7];
        clear - FR0 SB4 AH; lia. }
    assert (AWC7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m7 (ac_fr F + 408) 32).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
      split; [clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, A_V_OFF, A_V_SIZE in *; lia|].
      split; [clear; lia|]. exists (64 * ((ac_fr F + 408) / 64)), (64 * ((ac_fr F + 440 + 63) / 64)).
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      eapply wr_at_subA; [exact WB7| |];
        rewrite ?AM.nshz_val by (clear - FR0; Z.div_mod_to_equations; lia); rewrite !AM.shadow_of_div;
        clear - FR0 FR32; Z.div_mod_to_equations; lia. }
    assert (WSR7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG7 (ac_fr F + 408) 32).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP9|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !AM.shadow_of_div. rewrite !Z.shiftr_div_pow2 by (clear - FR0; Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. clear - FR0 FR32. Z.div_mod_to_equations. lia. }
    assert (SZW7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m7 (ac_sp F) 4096).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ7];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.IBIW_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A, AB.AMALLOC_STACK;
        clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A in *; lia. }
    assert (MAP7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m7 (ac_sp F - 4096) 4096).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact ST7| | |];
        clear - ALO ALS AL; unfold ARM_STACK_A in *; lia. }
    (* ==== __asan_memset(c + 8, 0, 32) (the AU site memsetA_spec_r2), back at + 0x2a88 ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply memsetA_spec_r2 with (RNG := RNG7) (SP := ac_sp F) (dst := ac_fr F + 408) (c := 0) (n := 32) (junk := qcm).
      1: reflexivity.
      1-4: clear - FR0 SB4 AH; lia.
      1: exact CM.
      1: { intros _. split; [exact ZC8| exact AWC7]. }
      1: exact RT7.
      1: exact MI7.
      1-2: clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
      1: exact SZW7.
      1: exact MAP7.
      1: left; clear - SB4 ALO ALS AL; unfold ARM_STACK_A in *; lia.
      1-3: reflexivity.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4| exact FP3].
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - ALO ALS TOP; unfold ARM_STACK_A in *; lia].
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE7|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP8| clear; lia].
      1: intros _; exact WSR7. }
    intros ms7a PO7a.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_post in PO7a.
    destruct PO7a as (gz0 & gz1 & gz2 & gz3 & gz4 & gz5 & gz6 & gz7 & gz8 & gz9 & gz10 & gz11 & gz12 & gz13 & m7a & -> & MU7a & WM7a
                     & MI7a & CZ7a & SZW7a & MAP7a).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_MSET2)
      by (clear; unfold W24.AU_IB_RET_MSET2; cbn; lia).
    (* ---- memset's windows: c + 8 .. c + 40, its stack window and that window's shadow; what lies apart ---- *)
    match type of MU7a with munch ?W _ _ => set (W7a := W) in MU7a end.
    assert (DW7a : forall A0 n0, (A0 + n0 <= ac_fr F + 408 \/ ac_fr F + 440 <= A0) ->
                   (A0 + n0 <= ac_sp F - 4096 \/ ac_sp F <= A0) ->
                   (A0 + n0 <= (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                    \/ (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 512 <= A0) ->
                   disjoint_from W7a A0 n0).
    { intros A0 n0 H0 H1 H2. subst W7a. cbn [disjoint_from]. rewrite NB5, SW5. clear - H0 H1 H2.
      repeat split; try exact I; lia. }
    assert (DFR7 : forall A0 n0, ac_fr F <= A0 -> A0 + n0 <= ac_fr F + 1128 -> 0 <= n0 ->
                   (A0 + n0 <= ac_fr F + 408 \/ ac_fr F + 440 <= A0) -> disjoint_from W7a A0 n0).
    { intros A0 n0 H1 H2 H3 H4. apply DW7a; [exact H4| |].
      - left. clear - H2 SB4 SB5 SB6. lia.
      - clear - H1 H2 FBr FSr AAB AB47 AL ALO ALS.
        unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, ARM_STACK_A in *.
        Z.div_mod_to_equations. lia. }
    assert (DSF7 : forall A0 n0, ac_sp F <= A0 -> A0 + n0 <= ac_sp F + 536 -> 0 <= n0 -> disjoint_from W7a A0 n0).
    { intros A0 n0 H1 H2 H3. apply DW7a.
      - right. clear - H1 SB4 SB5 SB6. lia.
      - right. exact H1.
      - right. clear - H1 SB5 SB6 AL AAB AB47. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        Z.div_mod_to_equations. lia. }
    assert (DIM7 : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W7a A0 n0).
    { intros A0 n0 H1 H2 H3. apply DW7a; left;
        [clear - H2 SB3; lia| clear - H2 SB3 SB4 SB5 SB6; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB; clear - H2 ALO ALS AL; unfold ARM_STACK_A in *;
          Z.div_mod_to_equations; lia]. }
    (* ---- the ctx store's reads and writes at m7a: the slots, sc_in's cell, c, st's next_in / avail_in ---- *)
    assert (S24a : rw_cells psegs m7a (ac_sp F + 24) [C8 (wz (ac_fr F + 400))])
      by (eapply rw_cells_transport; [exact S24s| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DSF7; clear; lia).
    assert (S72a : rw_cells psegs m7a (ac_sp F + 72) [C8 (wz (ac_fr F + 256))])
      by (eapply rw_cells_transport; [exact S72s| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DSF7; clear; lia).
    assert (S440a : rw_cells psegs m7a (ac_sp F + 440) [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE)])
      by (eapply rw_cells_transport; [exact S440s| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DSF7; clear; lia).
    assert (S472a : rw_cells psegs m7a (ac_sp F + 472) [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_BASIS)])
      by (eapply rw_cells_transport; [exact S472s| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DSF7; clear; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as (ivd & INivd & ILd & IHd).
    assert (CIN7 : rw_cells psegs m7 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [C8 (wz (A1 + 16))]).
    { apply (rw_cells_keepA m6 m7); [| exact CIN6]. intros a Ha. cbn [cells_size csize] in Ha.
      unfold A_DSLC_LO, A_DSLC_HI in ILd, IHd.
      apply ZP7; [clear - Ha; lia| right; left; exists ivd; split; [exact INivd| clear - Ha ILd IHd; lia]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA.
      intros [Hs|Hh]; [clear - Ha Hs SB3; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. clear - Ha Hh. lia. }
    assert (CINa : rw_cells psegs m7a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [C8 (wz (A1 + 16))])
      by (eapply rw_cells_transport; [exact CIN7| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DIM7; clear; lia).
    assert (C0a : rw_cells psegs m7a (ac_fr F + 400) [CB 8 qc0])
      by (eapply rw_cells_transport; [exact C0| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DFR7; clear; lia).
    assert (C40a : rw_cells psegs m7a (ac_fr F + 440) [CB 8 qc4])
      by (eapply rw_cells_transport; [exact C40| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DFR7; clear; lia).
    assert (CC7a : rw_cells psegs m7a (ac_fr F + 400)
                     [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk qc0)); C4 (wz 0); C4 (wz 0);
                      CB 24 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 24);
                      C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk qc4))]).
    { pose proof C0 as [[WQ0 _] _]. pose proof C40 as [[WQ4 _] _]. cbn in WQ0, WQ4.
      destruct WQ0 as [WQ0 _]. destruct WQ4 as [WQ4 _].
      assert (J : rw_cells psegs m7a (ac_fr F + 400)
                    ([CB 8 qc0] ++ [CB 32 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 32)] ++ [CB 8 qc4])).
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7a _ _ _)). split; [exact C0a|].
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7a _ _ _)).
        cbn [cells_size csize Nat.add].
        split; [replace (ac_fr F + 400 + Z.of_nat 8) with (ac_fr F + 408) by lia; exact CZ7a|].
        replace (ac_fr F + 400 + Z.of_nat 8 + Z.of_nat 32) with (ac_fr F + 440) by lia. exact C40a. }
      assert (EZ : repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 32
                   = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (wz 0) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4 (wz 0)
                     ++ repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 24)
        by (vm_compute; reflexivity).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast psegs);
        [exact J| cbn; repeat split; try exact I; reflexivity| |reflexivity].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.junk8_C8 qc0 WQ0) as EJ0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.junk8_C8 qc4 WQ4) as EJ4.
      cbn [cells_bytes cbytes app] in EJ0, EJ4 |- *. rewrite ?app_nil_r in EJ0, EJ4 |- *.
      rewrite EJ0, EJ4, EZ. rewrite <- !app_assoc. rewrite ?app_nil_r. reflexivity. }
    pose proof (rw_cells_split_CB psegs m7 (ac_fr F + 256) [] 56 jz1 _ [12%nat; 44%nat] ZB7 eq_refl) as ZB7'.
    cbn [app mk_CB_cells] in ZB7'.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 (ac_fr F + 256) [CB 12 _] _) ZB7'))
      as ST12.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m7 (ac_fr F + 256) [CB 12 _] _) ZB7'))
      as STT7.
    match type of ST12 with rw_cells _ _ _ [CB 12 ?k] => set (k12 := k) in ST12 end.
    assert (ST12w : rw_cells psegs m7 (ac_fr F + 256)
                      [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 k12)));
                       C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 k12)))]).
    { pose proof ST12 as [[WK _] _]. cbn in WK. destruct WK as [WK _].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast psegs);
        [exact ST12| cbn; repeat split; try exact I| |reflexivity].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.junk8_C8 (firstn 8 k12) ltac:(rewrite length_firstn; clear - WK; lia)) as EK1.
      pose proof (junk4_C4A (skipn 8 k12) ltac:(rewrite length_skipn; clear - WK; lia)) as EK2.
      cbn [cells_bytes cbytes app] in EK1, EK2 |- *. rewrite ?app_nil_r in EK1, EK2 |- *.
      rewrite EK1, EK2. rewrite ?app_nil_r. apply firstn_skipn. }
    assert (ST12a : rw_cells psegs m7a (ac_fr F + 256)
                      [C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 k12)));
                       C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 k12)))])
      by (eapply rw_cells_transport; [exact ST12w| exact MU7a| exact WM7a|]; cbn [cells_size csize]; apply DFR7; clear; lia).
    exact (inf_back_AU_c05 F RNG d s s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP3 FP8 SB0 SBB EBND m1 WM1 VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 errv3 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC FR0 FR8 WM04 m5 MU5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q2 q3 B2' B3' ELA5 B4R FRB m6 MU6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 HP6 HA6 TR6 LRL6 IB16 IB26 IB36 SZ06 SW6 GLOB6 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA ist zr d5 s7 RNG7 LE7 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn HP7 SO7 AEF7 RT7 ST7 ZP7 RCR PERMnb WS7 WN7 SN7 Sst jz1 jz2 BR7 SAP7 HA6x LX6 BST7 LA0x x2q x3q x4q X2 X3 X4 ELA6 ZSo7 ZCo7 SZW7 gz0 gz1 gz2 gz3 gz4 gz5 gz6 gz7 gz8 gz9 gz10 gz11 gz12 gz13 m7a MU7a WM7a MI7a SZW7a MAP7a DW7a DFR7 S24a S72a S440a S472a ivd ILd IHd CINa CC7a STT7 ST12a).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c03 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (t1 s0 a0 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FP1 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FP2 : ExecF.rng RNG (ShadowA.shadow_of (ac_lo F)) (ShadowA.shadow_of (ABase.al_top (ac_L F)) - ShadowA.shadow_of (ac_lo F))),
    forall (FP3 : ExecF.rng RNG 65536 (AddrAU.seg3_hi - 65536)),
    forall (FP4 : ExecF.rng RNG (ShadowA.shadow_of 65536) (ShadowA.shadow_of AddrAU.seg3_hi - ShadowA.shadow_of 65536)),
    forall (FP8 : ExecF.rng RNG (ac_fr F) 2048),
    forall (FP9 : ExecF.rng RNG (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (r : Z),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (DK1 : AKitDefs.dkeepA d d1),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    forall (FV : Z.b2z (ArmKit25A.flagD d1).1 = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (DK2 : AKitDefs.dkeepA d1 d2),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (SL16 : rw_cells psegs m (ac_s1 F + 16) [C8 (wz (ac_fr F + 408))]),
    forall (SL24 : rw_cells psegs m (ac_s1 F + 24) [C8 (wz (ac_fr F + 400))]),
    forall (SL72 : rw_cells psegs m (ac_s1 F + 72) [C8 (wz (ac_fr F + 256))]),
    forall (SL440 : rw_cells psegs m (ac_s1 F + 440) [C8 (wz ASpFrame.A_SCI_BASE)]),
    forall (SL472 : rw_cells psegs m (ac_s1 F + 472) [C8 (wz ASpFrame.A_FNV_BASIS)]),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 : list byte),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (FRM4 : frm0 fc4),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (DK3 : AKitDefs.dkeepA d2 d3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (INBB : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (BI4 : bytes_at psegs m4 (A1 + 16) (Stdio.to_bytes inb)),
    forall (WM4 : wmono psegs m3 m4),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    forall (jl : list byte),
    forall (LOC : rw_cells psegs m (ac_fr F + 32) [CB 448 jl]),
    let jc : list byte := firstn 48 (skipn 32 (skipn 112 (skipn 224 jl))) in
    forall (BST4 : rw_cells psegs m4 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (FR0 : 0 <= ac_fr F),
    forall (FR8 : ac_fr F mod 8 = 0),
    forall (ZST4 : ShadowA.shz0 psegs m4 (ac_fr F + 256) 112),
    forall (WM04 : wmono psegs m m4),
    forall (WB4 : wr_at psegs m4 (ShadowA.shadow_of (ac_fr F) + 4) 56),
    forall (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 : word),
    forall (m5 : mem),
    forall (MU5 : munch [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (m45 : mem),
    let W5 : list (Z * Z) := [(ac_sp F - 4096, ac_sp F); (ShadowA.shadow_of (ac_sp F - 4096), ShadowA.shadow_of (ac_sp F - 4096) + Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096))] in
    forall (MUa5 : munch W5 m4 m45),
    forall (WMa5 : wmono psegs m4 m45),
    forall (MUb5 : munch [(ac_fr F + 256, ac_fr F + 256 + 112)] m45 m5),
    forall (WMb5 : wmono psegs m45 m5),
    forall (WMc5 : wmono psegs m5 m45),
    forall (S8 : ac_sp F mod 8 = 0),
    forall (NB5 : Z.of_nat (ShadowA.nshz (ac_sp F - 4096) 4096) = 512),
    forall (SW5 : ShadowA.shadow_of (ac_sp F - 4096) = (ac_sp F - 4096) / 8 + ShadowA.SHB),
    forall (DW5 : forall A0 n0 : Z, A0 + n0 <= ac_sp F - 4096 \/ ac_sp F <= A0 -> A0 + n0 <= (ac_sp F - 4096) / 8 + ShadowA.SHB \/ (ac_sp F - 4096) / 8 + ShadowA.SHB + 512 <= A0 -> disjoint_from W5 A0 n0),
    forall (VPL : AddrAU.seg3_hi <= V_A F /\ V_A F + A_V_SIZE <= AB.KLS \/ LayoutA.HIGHMEM_LO <= V_A F /\ V_A F + A_V_SIZE <= ATOP),
    forall (MO5 : BA.MA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m5 c4 LA3 LBL3 errv3),
    forall (CC5 : rw_cells psegs m5 (ac_fr F + 400) [CB 48 jc]),
    forall (PF05 : presFA AI F (winA24 F) m m5),
    forall (HP5 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m5),
    forall (FAR5 : LRA.fa_ready1A m5),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB35 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LA0' : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1' B2' B3' B4' : Z),
    forall (ELA5 : LA3 = LA0' ++ [(q4, B4', 32784); (q3, B3', 32784); (q2, B2', 16400); (q1, B1', 8208)]),
    forall (CWIN5 : rw_cells psegs m5 AddrAU.d_sc_win [C8 (wz (B4' + 16))]),
    forall (B4R : AB.ablk B4' (B4' + 32784) /\ B4' + 32784 <= ATOP),
    forall (S64 : rw_cells psegs m5 (ac_sp F + 64) [C8 (wz ASpFrame.A_FAR_BASE)]),
    forall (S408' : rw_cells psegs m5 (ac_sp F + 408) [C8 (wz ASpFrame.A_SCW_BASE)]),
    forall (FRB : ASpFrame.A_FAR_BASE + 1384 = AddrAU.d_fa_ready),
    forall (STZ3 : rw_cells psegs m5 (ac_fr F + 256) [CB 64 (firstn 64 (repeat (MemFill.ms_bb 0) 112)); CB 16 (firstn 16 (skipn 64 (repeat (MemFill.ms_bb 0) 112))); CB 32 (firstn 32 (skipn 16 (skipn 64 (repeat (MemFill.ms_bb 0) 112))))]),
    forall (STZ2 : rw_cells psegs m5 (ac_fr F + 256 + Z.of_nat (cells_size [CB 64 (firstn 64 (repeat (MemFill.ms_bb 0) 112))])) [CB 16 (firstn 16 (skipn 64 (repeat (MemFill.ms_bb 0) 112))); CB 32 (firstn 32 (skipn 16 (skipn 64 (repeat (MemFill.ms_bb 0) 112))))]),
    forall (HKW : rw_cells psegs m5 (ac_fr F + 320) (PSpFrame.zcells (PSpFrame.zjunks 2 (firstn 16 (skipn 64 (repeat (MemFill.ms_bb 0) 112)))) ++ [])),
    ExecF.evtF psegs RNG4 (fun ms' : machine_state => ImplA.implMDA RNG4 (DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackInit_m hk zstrm0 (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) false)) (fun r14 : option inflate_state * zstrm * Z => match r14 with | (Some st, z0, rc0) => if negb (rc0 =? Z_OK) then DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) else DslMonad.bindD DslPrimD.tget (fun t7 : zt => DslMonad.bindD (DslPrimD.tput (zt_set_win t7 (InfBack.ibr_win (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))))) (fun _ : unit => DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) z0)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength (inb, d3).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if (ArmKit25A.flagD d1).1 then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))))) | (None, _, rc0) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) end) (inb, d3).2) s (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR (wz W24.AU_IB_RET_MSET) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) r0 r1 r2 s0 (wz (ac_sp F)) (wz (ac_fr F + 256)) r3 r4 r5 r6 r7 r8 r9 (wz (dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)))) (wz (Prelim.zlength inb)) (wz (Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8)) (wz (ac_fr F + 160)) (wz (ac_fr F + 256)) (wz (ShadowA.shadow_of (ac_fr F))) (wz 1) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) r10 r11 r12 r13) FR4 (wz W24.AU_IB_RET_MSET) fc4 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s t1 s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP8 FP9 SB0 SBB EBND m1 WM1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV DK1 BR m3 WM3 c3 ED1 FV DK2 WM13 LA3 LBL3 errv3 SL16 SL24 SL72 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 FR4 fc4 m4 c4 FRM4 EH4 EA4 DK3 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC jc BST4 FR0 FR8 ZST4 WM04 WB4 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 m5 MU5 WM5 MI5 m45 W5 MUa5 WMa5 MUb5 WMb5 WMc5 S8 NB5 SW5 DW5 VPL MO5 CC5 PF05 HP5 FAR5 IB15 IB25 IB35 LA0' q1 q2 q3 q4 B1' B2' B3' B4' ELA5 CWIN5 B4R S64 S408' FRB STZ3 STZ2 HKW.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x10d0: the hooks into st (zalloc / zfree, masked by fa_ready) ; inflateBackInit_(st, wb, sc_win, "1.4", 112)
            (W24.au24_s4) ==== *)
    eapply (W24.au24_s4 FR4 fc4 (ac_sp F) (V_A F) (ac_fr F) _ RNG4 m5
              (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))) 7 + 8)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FAR_BASE
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE (B4' + 16)).
    1: { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
         pose proof (Z.mod_pos_bound (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))) (2 ^ 3)
                       ltac:(lia)) as LU.
         clear - LU. lia. }
    1: clear - ALO ALS AL; unfold ARM_STACK_A in *; lia.
    1: clear - AAB AB47; lia.
    1: clear - SB3; lia.
    1: clear - SB4 AH; lia.
    1-4: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FAR_BASE,
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE; lia.
    1: clear - B4R AH; unfold AB.ablk, AB.AIMG_HI, AB.KLS in *; lia.
    1: exact MI5.
    1: exact S64.
    1: rewrite FRB; exact FAR5.
    1: exact S408'.
    1: rewrite SBW; exact CWIN5.
    1: exact HKW.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: rewrite FRB; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP3| clear; lia].
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: rewrite SBW; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP3| clear; lia].
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
       eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP8| clear; lia].
    intros m6 MU6 WM6 MI6 HK6.
    (* ---- the invariant at m6 across the hook words (ArmBandA) ---- *)
    assert (BW6 : BA.bandA F [(ac_fr F + 320, ac_fr F + 336)]).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    pose proof (BA.minvo_bandA LIB hp AI glob_shzA LRF GSF F RNG4 d3 s m5 m6 c4 LA3 LBL3 errv3 _ MO5 AOKs MU6 WM6 BW6 MI6) as MO6.
    pose proof (presFA_band24 F RNG4 s LA3 LBL3 m5 m5 m6 _ HP5 AOKs MU6 WM6 BW6
                  ltac:(constructor; [cbn [fst snd]; intros y Hy; left; lia| constructor])) as P56.
    assert (PF06 : presFA AI F (winA24 F) m m6)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF05| exact P56]).
    assert (CC6 : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc])
      by (eapply rw_cells_transport; [exact CC5| exact MU6| exact WM6|]; cbn [disjoint_from cells_size csize]; split; [lia| exact I]).
    (* the band's open shadow at m6 (memset's stack windows, st's bytes, the hook words: all apart from it) *)
    assert (BST6 : rw_cells psegs m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
    { eapply rw_cells_transport; [| exact MU6| exact WM6|].
      - eapply rw_cells_transport; [| exact MUb5| exact WMb5|].
        + eapply rw_cells_transport; [exact BST4| exact MUa5| exact WMa5|].
          change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24.
          apply DW5; rewrite ?AM.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
            clear - SB4 ALO ALS AL S8 FR8 FR0; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia.
        + change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24.
          cbn [disjoint_from]. split; [| exact I].
          clear - SB1 SB2 FBr FSr; unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
      - change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24.
        cbn [disjoint_from]. split; [| exact I].
        clear - SB1 SB2 FBr FSr; unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia. }
    (* ---- what inflateBackInit_ reads at m6 ---- *)
    pose proof MO6 as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                       & SPC6 & MI6' & STK6 & AUX6 & RTC6 & SZ06 & SW6 & SHZV6 & GLOB6 & VH6 & PEN6).
    destruct LR6 as (HA6 & (STA6 & FAR6) & TR6 & LRL6 & _).
    pose proof (VERS m6 MI6 GLOB6) as (VB6 & VS6).
    (* st as a fresh z_stream at m6: the memset's zeros around the two hook words *)
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m5 (ac_fr F + 256) [CB 64 _] _) STZ3))
      as P64.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m5 _ [CB 16 _] _) STZ2)) as P32.
    match type of P32 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 336) in P32 by (cbn; lia) end.
    assert (P64' : rw_cells psegs m6 (ac_fr F + 256) [CB 64 (firstn 64 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 112))]).
    { eapply rw_cells_transport; [exact P64| exact MU6| exact WM6|]. cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
    match type of P32 with rw_cells _ _ _ [CB 32 ?j] =>
      assert (P32' : rw_cells psegs m6 (ac_fr F + 336) [CB 32 j])
        by (eapply rw_cells_transport; [exact P32| exact MU6| exact WM6|]; cbn [disjoint_from cells_size csize]; split; [lia| exact I]) end.
    assert (FRZ6 : rw_cells psegs m6 (ac_fr F + 256) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA).
    { match type of P32' with rw_cells _ _ _ ?c3 => match type of HK6 with rw_cells _ _ _ ?c2 =>
        assert (J : rw_cells psegs m6 (ac_fr F + 256) ([CB 64 (firstn 64 (repeat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemFill.ms_bb 0) 112))] ++ (c2 ++ c3)))
      end end.
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m6 _ _ _)). split; [exact P64'|].
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m6 _ _ _)).
        cbn [cells_size csize Nat.add]. split.
        - replace (ac_fr F + 256 + Z.of_nat 64) with (ac_fr F + 320) by lia. exact HK6.
        - replace (ac_fr F + 256 + Z.of_nat 64 + Z.of_nat 16) with (ac_fr F + 336) by lia. exact P32'. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast psegs);
        [exact J| vm_compute; repeat split; reflexivity| vm_compute; reflexivity| vm_compute; reflexivity]. }
    (* st's shadow at m6: zero (memset and the hooks wrote st's bytes only) *)
    assert (ZST6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m6 (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in ZST4 |- *.
      assert (SHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F + 256)
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32)
        by (rewrite !AM.shadow_of_div; clear - FR8 FR0; Z.div_mod_to_equations; lia).
      assert (NS : Z.of_nat (length (repeat (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_fr F + 256) 112))) = 14).
      { rewrite repeat_length, AM.nshz_val by lia. clear - FR8 FR0. Z.div_mod_to_equations. lia. }
      eapply bytes_at_transport; [| exact MU6| rewrite NS, SHS; cbn [disjoint_from]; split; [| exact I];
                                       clear - SB1 SB2 FBr FSr; unfold AB.ablk, AB.KLS, AB.AIMG_HI,
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia].
      eapply bytes_at_transport; [| exact MUb5| rewrite NS, SHS; cbn [disjoint_from]; split; [| exact I];
                                       clear - SB1 SB2 FBr FSr; unfold AB.ablk, AB.KLS, AB.AIMG_HI,
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia].
      eapply bytes_at_transport; [exact ZST4| exact MUa5|]. rewrite NS, SHS.
      apply DW5; rewrite ?AM.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
        clear - SB4 ALO ALS AL S8 FR8 FR0; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia. }
    assert (SZWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m6 (bv_unsigned (wz (ac_sp F)))
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.IBIW_STACK_A).
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ06];
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.IBIW_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A, AB.AMALLOC_STACK in *;
        clear - ALO ALS AAB AB47 AL; lia. }
    (* the model's window bits as the machine's: 8 + (b & 7) *)
    assert (EWB : Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))) 7 + 8
                  = 8 + Z.of_N (fst (AH.choiceDA 8 d))).
    { unfold AH.choiceDA. rewrite <- UV.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [b' d'] eqn:EU. cbn [fst] in BR |- *.
      rewrite <- UV in BR. cbn [fst] in BR.
      change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
      change ((8 =? 0)%N) with false. cbv iota.
      rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 8) with 8. lia. }
    rewrite EWB.
    assert (WB8 : 8 <= 8 + Z.of_N (fst (AH.choiceDA 8 d)) <= 15).
    { unfold AH.choiceDA. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d) as [z0 dz]. cbn [fst].
      change ((8 =? 0)%N) with false. cbv iota.
      pose proof (N.mod_lt (Z.to_N z0) 8 ltac:(discriminate)) as NL. clear - NL. lia. }
    pose proof DK1 as (_ & _ & _ & _ & _ & _ & _ & _ & EN1 & EO1 & _).
    pose proof DK2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO2 & _).
    pose proof DK3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO3 & _).
    pose proof DK1 as (_ & _ & _ & _ & _ & _ & _ & _ & EN1' & _).
    pose proof DK2 as (_ & _ & _ & _ & _ & _ & _ & _ & EN2 & _).
    pose proof DK3 as (_ & _ & _ & _ & _ & _ & _ & _ & EN3 & _).
    pose proof RM as (_ & RMA & _).
    (* ==== r <- zliftD inflateBackInit_ (zib_libA_r2's zib_initA) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    apply AH.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2.zib_initA AI RESV zib_libA_r2
                (ac_L F) RNG4 d3 s (ac_lb F ++ LA3) LBL3 (ac_fk F) m6).
      all: lazymatch goal with
        | |- AMI.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP6
        | |- AMI.aresv_ok _ _ => exact RESVOK
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
        | |- LRA.lbl_relA _ _ => exact LRL6
        | |- VmRepA.aef_cells _ _ _ _ _ => exact AEF6
        | |- 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 _ < _ => exact (VmRepA.vw_sched32 _ WF6)
        | |- 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n _ =>
            pose proof (VmRepA.vw_alloc_n _ WF6) as XA; clear - XA; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n _ + 1 < _ =>
            rewrite EN3, EN2, EN1; clear - RMA; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in *; lia
        | |- Forall _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg _) => exact (VmRepA.vw_cfg _ WF6)
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_ids _ DI3)
        | |- mem_inv _ _ => exact MI6
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC6
        | |- stk _ _ _ _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia); exact STK6
        | |- ATOP + 4096 <= _ => exact ALO
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= _ =>
            clear - ALO AL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia
        | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.IBIW_STACK_A <= _ =>
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia);
            unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.IBIW_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A, AB.AMALLOC_STACK in *;
            clear - ALS; lia
        | |- bv_unsigned _ <= AB.al_top _ =>
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia); exact TOP
        | |- bv_unsigned (Z_to_bv 64 _) mod 16 = 0 =>
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia);
            clear - A32; Z.div_mod_to_equations; lia
        | |- bv_unsigned (Z_to_bv 64 _) mod 2 = 0 => vm_compute; reflexivity
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 _ _ _ _ => exact SZWI
        | |- _ = Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A => reflexivity
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 _ => exact FRM4
        | |- In [AB.AMALLOC_PC; _] _ => apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | |- In [AB.AMALLOC_PC] _ => exact UZ1
        | |- bytes_at _ _ _ _ => exact VB6
        | |- exists _, _ => exact VS6
        | |- rw_cells _ _ _ _ => exact FRZ6
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ _ _ => exact ZST6
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng _ _ =>
            clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA, A_V_OFF, A_V_SIZE in *; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA _ _ _ =>
            exists cf, (ac_fr F), (AF.fk_fsize cf); split; [exact INFr|];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear - FSr; lia
        | |- _ \/ _ => left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA;
                       clear - SB4 ALO AL; lia
        | |- _ mod 8 = 0 => clear - FR32; Z.div_mod_to_equations; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (_ + 256)) _ =>
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP9|];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA;
            rewrite AM.nshz_val by lia; rewrite !AM.shadow_of_div; clear - FR0 FR32; Z.div_mod_to_equations; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ (_ + 256) _ =>
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP8|];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.ZSTRM_SIZE_BA; clear; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
            first [exact FP1| exact FP2| exact FP3| exact FP4]
        | |- 8 <= _ <= 15 =>
            unfold AH.choiceDA; destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d); cbn [fst];
            change ((8 =? 0)%N) with false; cbv iota;
            pose proof (N.mod_lt (Z.to_N z) 8 ltac:(discriminate)) as NL; clear - NL; lia
        | |- 0 < _ < 2 ^ 64 => clear - B4R AH; unfold AB.ablk, AB.AIMG_HI, AB.KLS in *; lia
        | |- 0 < _ => clear - FR0; lia
        | |- _ <= _ + 256 => clear - SB3; lia
        | |- ?g => idtac "A24-IBIW-OPEN" g; fail 1
        end. }
    cbv beta. intros [[[os zr] rcv] d5] s7 RNG7 ms7 PO7.
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiw_postA] in PO7.
    destruct PO7 as (LE7 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & FR7 & fc7
                     & m7 & nbk & NLk & -> & FRM7 & ED5 & AN5 & IDS5 & NDnb & LRn & HP7 & SO7 & AEF7 & MI7 & RT7 & ST7 & SZ7
                     & ZP7 & ZST7 & RCR & OS).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in ST7, SZ7, ZP7
      by (clear - AAB AB47 ALO ALS AL; unfold ARM_STACK_A in *; lia).
    rewrite <- app_assoc in HP7, ZP7.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_INIT)
      by (clear; unfold W24.AU_IB_RET_INIT; cbn; lia).
    pose proof MO6 as (_ & _ & _ & _ & _ & _ & LR6x & _). destruct LR6x as (HA6x & LX6).
    assert (MPH67 : forall x : word, ac_fr F + 256 <= bv_unsigned x < ac_fr F + 368 -> m6 x <> None).
    { intros x Hx. refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m6 _ _ FRZ6 _ x _);
        [clear - SB3; lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA; cbn; lia]. }
    (* c across inflateBackInit_: a client byte of the fake frame, not st's, not the hooks' counters *)
    assert (CC7 : rw_cells psegs m7 (ac_fr F + 400) [CB 48 jc]).
    { apply (rw_cells_keepA m6 m7); [| exact CC6]. cbn [cells_size csize]. intros a Ha.
      apply ZP7.
      - clear - Ha SB3 SB4 AH. lia.
      - right; right; left. exists (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)). split.
        + apply in_or_app. right. exact INFr.
        + cbn [AB.ab_addr AB.ab_size]. clear - Ha FSr. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA.
        intros [Hs|Hh]; [clear - Hs Ha; lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. clear - Hh Ha SB3. lia. }
    (* the band's open shadow across inflateBackInit_: the shadow of fake-frame bytes, a client range of its keep *)
    assert (SHK7 : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4 <= a
                             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 60 ->
                   m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                   /\ (wview psegs m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                       wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha. pose proof Ha as Ha'. rewrite AM.shadow_of_div in Ha'.
      apply ZP7.
      - clear - Ha SB1 SB2. unfold AB.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
      - right; right; right. exists (8 * (a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply AMI.shad_unshad].
        right; right. exists cf, (ac_fr F), (AF.fk_fsize cf). split; [apply in_or_app; right; exact INFr|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        clear - Ha' FSr F8r. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibiwStmt.ibiwX, LRA.fp_strmA.
        intros [Hs|Hh].
        + clear - Hs Ha SB1 SB2 FBr FSr.
          unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh.
          clear - Hh Ha SB1. unfold AB.KLS in SB1. lia. }
    assert (BST7 : rw_cells psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
    { apply (rw_cells_keepA m6 m7); [| exact BST6].
      change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24. intros a Ha.
      apply SHK7. clear - Ha. lia. }
    (* the band's shadow writable at m7 (pscratchA's fkband cells at m, wmono to m6, the keep since) *)
    assert (WB7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m7
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) 56).
    { assert (WB6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m6
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) 56)
        by (eapply wr_at_transport; [| exact WM6]; eapply wr_at_transport; [exact WB4| exact WM5]).
      destruct WB6 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      apply (proj2 (SHK7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4 + i) ltac:(clear - Hi; lia))).
      exact (W2 i Hi). }
    exact (inf_back_AU_c04 F RNG d s t1 s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP3 FP8 FP9 SB0 SBB EBND m1 WM1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV BR m3 WM3 ED1 FV WM13 LA3 LBL3 errv3 SL16 SL24 SL72 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 m4 c4 EH4 EA4 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC FR0 FR8 WM04 m5 MU5 WM5 m45 WMa5 WMb5 WMc5 S8 NB5 SW5 VPL IB15 IB25 IB35 LA0' q1 q2 q3 q4 B1' B2' B3' B4' ELA5 B4R FRB m6 MU6 WM6 MO6 PF06 CC6 REL6 WF6 CH6 SCR6 HP6 HA6 TR6 LRL6 IB16 IB26 IB36 SZ06 SW6 GLOB6 FRZ6 EWB WB8 EN1 EO1 EO2 EO3 EN1' EN2 EN3 RMA os zr rcv d5 s7 RNG7 LE7 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 FR7 fc7 m7 nbk NLk FRM7 ED5 AN5 LRn HP7 SO7 AEF7 MI7 RT7 ST7 SZ7 ZP7 RCR OS HA6x LX6 MPH67 CC7 BST7 WB7).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c02 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (t1 s0 a0 s3 s9 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (AOKs : actx_siteA F),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FP1 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FP2 : ExecF.rng RNG (ShadowA.shadow_of (ac_lo F)) (ShadowA.shadow_of (ABase.al_top (ac_L F)) - ShadowA.shadow_of (ac_lo F))),
    forall (FP3 : ExecF.rng RNG 65536 (AddrAU.seg3_hi - 65536)),
    forall (FP4 : ExecF.rng RNG (ShadowA.shadow_of 65536) (ShadowA.shadow_of AddrAU.seg3_hi - ShadowA.shadow_of 65536)),
    forall (FP8 : ExecF.rng RNG (ac_fr F) 2048),
    forall (FP9 : ExecF.rng RNG (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (MU1 : munch [(ShadowA.shadow_of (ac_fr F) + 32, ShadowA.shadow_of (ac_fr F) + 56)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (BST1 : rw_cells psegs m1 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (r : Z),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (m2 : mem),
    forall (WM2 : wmono psegs m1 m2),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (DK1 : AKitDefs.dkeepA d d1),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    let c3 : VmCells.vmc := dsl_flag_spec_r2.flag_vmc (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)) in
    forall (ED1 : d1 = (A_hsiteS.u8DA d).2),
    forall (FV : Z.b2z (ArmKit25A.flagD d1).1 = dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d))),
    forall (DK2 : AKitDefs.dkeepA d1 d2),
    forall (MU13 : munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] m1 m3),
    forall (WM13 : wmono psegs m1 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (SL16 : rw_cells psegs m (ac_s1 F + 16) [C8 (wz (ac_fr F + 408))]),
    forall (SL24 : rw_cells psegs m (ac_s1 F + 24) [C8 (wz (ac_fr F + 400))]),
    forall (SL64 : rw_cells psegs m (ac_s1 F + 64) [C8 (wz ASpFrame.A_FAR_BASE)]),
    forall (SL72 : rw_cells psegs m (ac_s1 F + 72) [C8 (wz (ac_fr F + 256))]),
    forall (SL408 : rw_cells psegs m (ac_s1 F + 408) [C8 (wz ASpFrame.A_SCW_BASE)]),
    forall (SL440 : rw_cells psegs m (ac_s1 F + 440) [C8 (wz ASpFrame.A_SCI_BASE)]),
    forall (SL472 : rw_cells psegs m (ac_s1 F + 472) [C8 (wz ASpFrame.A_FNV_BASIS)]),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 : list byte),
    forall (ELA : LA3 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SBI : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SBO : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SBD : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SBW : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (A1R : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= ATOP),
    forall (A4R : AddrAU.seg3_hi <= A4 /\ A4 + 32784 <= ATOP),
    forall (DIN : A1 + 16 <> 0),
    forall (DWIN : A4 + 16 <> 0),
    forall (PROG2 : 0 < Prelim.zlength (DState.d_prog d2)),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG4 : ExecF.footprint),
    forall (LE4 : ITreeAU2.fp_le RNG RNG4),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m4 : mem),
    forall (c4 : VmCells.vmc),
    forall (FRM4 : frm0 fc4),
    forall (MO4 : A_minvA.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m4 c4 LA3 LBL3 errv3),
    forall (EH4 : VmCells.mv_h c4 = VmCells.mv_h c3),
    forall (EA4 : VmCells.mv_arena c4 = VmCells.mv_arena c3),
    forall (DK3 : AKitDefs.dkeepA d2 d3),
    forall (MF3 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : ArmSpecA.dinv d3),
    forall (INBL : Prelim.zlength inb <= 8192),
    forall (INBB : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (BI4 : bytes_at psegs m4 (A1 + 16) (Stdio.to_bytes inb)),
    forall (MU4 : munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - stage_siteAo_r2.STAGE_STACK_A, ac_sp F)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (PF04 : presFA AI F (winA24 F) m m4),
    forall (S72 : rw_cells psegs m4 (ac_sp F + 72) [C8 (wz (ac_fr F + 256))]),
    forall (V4 : VmCells.VAT psegs m4 (V_A F) c4),
    forall (SCR4 : scratch_okA m4 d3 LA3),
    forall (HP4 : AHEAPa (ac_L F) RNG4 (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA3 ++ LBL3) ++ ac_fk F) m4),
    forall (SO4 : StdioFilesA.stdout_file m4 (ModelA.psa_so s)),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + Prelim.zlength (DState.d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + Prelim.zlength (DState.d_prog d3) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (MI4 : mem_inv psegs m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (RTC4 : RtCellsA.rt_cellsA m4),
    forall (SZ04 : StackA.stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (CAPV : Z.of_N (stage_siteAo_r2.scr_capA 0) = 8192),
    forall (NR4 : 0 <= Prelim.zlength inb < 2 ^ 64),
    forall (cf : Z),
    forall (INFr : In {| BA.AB.ab_kind := BA.AB.ABFake cf; BA.AB.ab_addr := ac_fr F; BA.AB.ab_size := BA.AF.fk_fsize cf |} (ac_fk F)),
    forall (FSr : 1128 <= BA.AF.fk_fsize cf),
    forall (FBr : BA.AB.ablk (ac_fr F) (ac_fr F + BA.AF.fk_fsize cf)),
    forall (F8r : ac_fr F = 8 * (ac_fr F / 8)),
    forall (SB1 : BA.AB.KLS < ShadowA.shadow_of (ac_fr F) + 4),
    forall (SB2 : ShadowA.shadow_of (ac_fr F) + 60 <= LayoutA.HIGHMEM_LO),
    forall (SB3 : AddrAU.seg3_hi <= ac_fr F),
    forall (SB4 : ac_fr F + 1128 <= ATOP),
    forall (SB5 : ATOP + 4096 <= ac_lo F),
    forall (SB6 : ac_lo F + 131072 <= ac_sp F),
    forall (SB7 : ac_sp F + 536 <= ac_ab F),
    forall (SB8 : ac_ab F <= 2 ^ 47),
    forall (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)),
    ImplA.implMDA RNG4 (DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackInit_m hk zstrm0 (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) false)) (fun r0 : option inflate_state * zstrm * Z => match r0 with | (Some st, z0, rc0) => if negb (rc0 =? Z_OK) then DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) else DslMonad.bindD DslPrimD.tget (fun t7 : zt => DslMonad.bindD (DslPrimD.tput (zt_set_win t7 (InfBack.ibr_win (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))))) (fun _ : unit => DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) z0)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength (inb, d3).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if (ArmKit25A.flagD d1).1 then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)))) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false (inb, d3).1 (true, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, (inb, d3).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength (inb, d3).1)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))))) | (None, _, rc0) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) end) (inb, d3).2) s (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms') (MS (mkR (wz W24.AU_IB_RET_STAGE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) t0' t1' t2' s0 (wz (ac_sp F)) (wz (Prelim.zlength inb)) a1' a2' a3' a4' a5' a6' a7' (wz (dsl_flag_spec_r2.flag_val (VmCells.set_pc c (U_u8.u8_pc c)) (Stdio.to_bytes (DState.d_prog d)))) (wz (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)))) (wz (Z.land (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))) 7 + 8)) (wz (ac_fr F + 160)) (wz (Z.of_N 24)) (wz (ShadowA.shadow_of (ac_fr F))) (wz 1) (wz (Z.of_N 24)) (wz (V_A F)) (wz (V_A F + 576)) t3' t4' t5' t6') FR4 (wz W24.AU_IB_RET_STAGE) fc4 None m4 (seg_rom psegs)).
  Proof.
    intros F RNG d s t1 s0 a0 s3 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs d1 d2 ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP8 FP9 SB0 SBB EBND m1 MU1 WM1 BST1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV DK1 BR m3 WM3 c3 ED1 FV DK2 MU13 WM13 LA3 LBL3 errv3 SL16 SL24 SL64 SL72 SL408 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m4 c4 FRM4 MO4 EH4 EA4 DK3 MF3 DI3 INBL INBB BI4 MU4 WM4 PF04 S72 V4 SCR4 HP4 SO4 IB14 IB24 IB34 MI4 STK4 RTC4 SZ04 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x10b8: s3 = in_n ; s6 = &st ; __asan_memset(st, 0, 112) (W24.au24_s3) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W24.au24_s3 FR4 fc4 (ac_sp F) (V_A F) (ac_fr F) _ RNG4 m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb));
      [ exact NR4 | clear - ALO ALS AL; unfold ARM_STACK_A in *; lia | clear - AAB AB47; lia
      | clear - SB3; lia | clear - SB4 AH; lia | exact MI4 | exact S72
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia]
      | ].
    (* ---- st's 112 bytes at m4: the locals band's CB 448 at m, cut [224; 112; 112], carried by the three windows ---- *)
    pose proof PSC as (_ & _ & _ & _ & (jl & LOC) & BAND0 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS in LOC.
    pose proof (rw_cells_split_CB psegs m (ac_fr F + 32) [] 448 jl [] [224%nat; 112%nat; 112%nat] LOC eq_refl) as LOC3.
    cbn [app mk_CB_cells] in LOC3.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_fr F + 32) [CB 224 _] _) LOC3))
      as LOC2.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 112 _] _) LOC2)) as ST0.
    match type of ST0 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 256) in ST0 by (cbn; lia) end.
    match type of ST0 with rw_cells _ _ _ [CB 112 ?j] => set (jst := j) in ST0 end.
    assert (ST4 : rw_cells psegs m4 (ac_fr F + 256) [CB 112 jst]).
    { eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [| exact MU13| exact WM13|].
        + eapply rw_cells_transport; [exact ST0| exact MU1| exact WM1|].
          cbn [disjoint_from cells_size csize]. split; [| exact I].
          clear - FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + cbn [disjoint_from cells_size csize]. unfold V_A, A_V_OFF in *.
          clear - SB4 SB5 SB6 AL. unfold ARM_STACK_A in *. repeat split; try exact I; lia.
      - cbn [disjoint_from cells_size csize]. unfold V_A, A_V_OFF in *.
        clear - SB4 SB5 SB6 AL BK1 FSr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A in *.
        repeat split; try exact I; lia. }
    (* ---- c's 48 bytes at m4: the locals band cut [224; 112; 32; 48; 32] (c is not written before au24_s6's memset) ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_fr F + 32) [] 448 jl [] [224%nat; 112%nat; 32%nat; 48%nat; 32%nat] LOC eq_refl) as LOC5.
    cbn [app mk_CB_cells] in LOC5.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 224 _] _) LOC5)) as CR1.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 112 _] _) CR1)) as CR2.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 32 _] _) CR2)) as CR3.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [CB 48 _] _) CR3)) as CC0.
    clear CR1 CR2 CR3 LOC5.
    match type of CC0 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 400) in CC0 by (cbn; lia) end.
    match type of CC0 with rw_cells _ _ _ [CB 48 ?j] => set (jc := j) in CC0 end.
    assert (CC4 : rw_cells psegs m4 (ac_fr F + 400) [CB 48 jc]).
    { eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [| exact MU13| exact WM13|].
        + eapply rw_cells_transport; [exact CC0| exact MU1| exact WM1|].
          cbn [disjoint_from cells_size csize]. split; [| exact I].
          clear - FBr FSr SB1 SB2. unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *. lia.
        + cbn [disjoint_from cells_size csize]. unfold V_A, A_V_OFF in *.
          clear - SB4 SB5 SB6 AL. unfold ARM_STACK_A in *. repeat split; try exact I; lia.
      - cbn [disjoint_from cells_size csize]. unfold V_A, A_V_OFF in *.
        clear - SB4 SB5 SB6 AL BK1 FSr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A in *.
        repeat split; try exact I; lia. }
    (* ---- st's shadow at m4: zero (the open band pattern, carried from m1) ---- *)
    assert (BST4 : rw_cells psegs m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)).
    { eapply rw_cells_transport; [| exact MU4| exact WM4|].
      - eapply rw_cells_transport; [exact BST1| exact MU13| exact WM13|].
        change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24.
        cbn [disjoint_from]. pose proof (au24_vplA F AOK) as VPL. unfold V_A, A_V_OFF, A_V_SIZE in *.
        clear - SB1 SB2 SB5 SB6 AL VPL. unfold AB.KLS, ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        repeat split; try exact I; lia.
      - change (Z.of_nat (cells_size (W24.ib_cells W24.ib_sh_open))) with 24.
        cbn [disjoint_from]. pose proof (au24_vplA F AOK) as VPL. unfold V_A, A_V_OFF, A_V_SIZE in *.
        destruct BK1 as [BK1a _].
        clear - SB1 SB2 SB5 SB6 AL VPL BK1a.
        unfold AB.ablk, AB.KLS, AB.AIMG_HI, ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        repeat split; try exact I; lia. }
    assert (FR0 : 0 <= ac_fr F) by (clear - SB3; lia).
    assert (FR8 : ac_fr F mod 8 = 0) by (clear - FR32; Z.div_mod_to_equations; lia).
    destruct (ib_shz_openA m4 (ac_fr F) BST4 FR0 FR8) as (ZST4 & ZC4).
    (* ---- the band's shadow writable at m4 (pscratchA's fkband cells at m, wmono since) ---- *)
    assert (WM04 : wmono psegs m m4) by (eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM13| exact WM4]]).
    assert (WB4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m4
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) 56).
    { eapply wr_at_transport; [| exact WM04].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_wr_at psegs m _ _ 56 BAND0 ltac:(reflexivity)). }
    (* ---- memset(st)'s window: addressable, its shadow writable and in the footprint ---- *)
    assert (AWST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m4 (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
      split; [clear - AFR; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, A_V_OFF, A_V_SIZE in *; lia|].
      split; [lia|]. exists (64 * ((ac_fr F + 256) / 64)), (64 * ((ac_fr F + 368 + 63) / 64)).
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      eapply wr_at_subA; [exact WB4| |];
        rewrite ?AM.nshz_val by (clear - FR0; Z.div_mod_to_equations; lia); rewrite !AM.shadow_of_div;
        clear - FR0 FR32; Z.div_mod_to_equations; lia. }
    assert (WSR4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG4 (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP9|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !AM.shadow_of_div. rewrite !Z.shiftr_div_pow2 by (clear - FR0; Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. clear - FR0 FR32. Z.div_mod_to_equations. lia. }
    (* ---- memset's stack window below sp: zero shadow, mapped, in the footprint ---- *)
    assert (SZW4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m4 (ac_sp F) 4096).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ04];
        clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A in *; lia. }
    assert (MAP4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m4 (ac_sp F - 4096) 4096).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STK4| | |];
        clear - ALO ALS AL; unfold ARM_STACK_A in *; lia. }
    (* ==== __asan_memset(st, 0, 112) (the AU site memsetA_spec_r2), back at + 0x10d0 ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply memsetA_spec_r2 with (RNG := RNG4) (SP := ac_sp F) (dst := ac_fr F + 256) (c := 0) (n := 112) (junk := jst).
      1: reflexivity.
      1-4: clear - FR0 SB4 AH; lia.
      1: exact ST4.
      1: { intros _. split; [| exact AWST].
           exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0_shz psegs m4 (ac_fr F + 256) 112
                    ltac:(clear - FR0; lia) ltac:(clear; lia) ZST4). }
      1: exact RTC4.
      1: exact MI4.
      1-2: clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia.
      1: exact SZW4.
      1: exact MAP4.
      1: left; clear - SB4 ALO ALS AL; unfold ARM_STACK_A in *; lia.
      1-3: reflexivity.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4| exact FP3].
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - ALO ALS TOP; unfold ARM_STACK_A in *; lia].
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE4|];
         eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP8| clear; lia].
      1: intros _; exact WSR4. }
    intros ms5 PO5.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_post in PO5.
    destruct PO5 as (r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & m5 & -> & MU5 & WM5 & MI5
                     & STZ5 & SZW5 & MAP5).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_MSET)
      by (clear; unfold W24.AU_IB_RET_MSET; cbn; lia).
    (* ---- the invariant at m5: memset's stack window and its shadow (minvo_frameK at the hybrid m45), then st (ArmBandA) ---- *)
    assert (STM4 : forall x : word, ac_fr F + 256 <= bv_unsigned x < ac_fr F + 256 + 112 -> m4 x <> None).
    { intros x Hx. refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m4 _ _ ST4 _ x _);
        [clear - SB3; lia| cbn [cells_size csize]; lia]. }
    destruct (hybA m4 m5 (ac_fr F + 256) (ac_fr F + 256 + 112) _ MU5 WM5 STM4)
      as (m45 & MUa5 & WMa5 & MUb5 & WMb5 & MUc5 & WMc5 & ORm5).
    match type of MUa5 with munch ?W _ _ => set (W5 := W) in MUa5 end.
    assert (S8 : ac_sp F mod 8 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
    assert (NB5 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_sp F - 4096) 4096) = 512).
    { rewrite AM.nshz_val by (clear - ALO ALS AL; unfold ARM_STACK_A in *; lia). clear - S8. Z.div_mod_to_equations. lia. }
    assert (SW5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_sp F - 4096)
                  = (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by apply AM.shadow_of_div.
    assert (DW5 : forall A0 n0, (A0 + n0 <= ac_sp F - 4096 \/ ac_sp F <= A0) ->
                    (A0 + n0 <= (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
                     \/ (ac_sp F - 4096) / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 512 <= A0) ->
                    disjoint_from W5 A0 n0).
    { intros A0 n0 H1 H2. subst W5. cbn [disjoint_from]. rewrite NB5, SW5. repeat split; lia. }
    assert (MI45 : mem_inv psegs m45).
    { intros x b Hx. destruct (ORm5 x) as [E|E]; rewrite E in Hx; [exact (MI4 x b Hx)| exact (MI5 x b Hx)]. }
    assert (STK45 : stk psegs m45 (ac_lo F) (ac_sp F)).
    { eapply stk_transport; [exact STK4| exact MUa5| exact WMa5|]. intros x Hx.
      destruct (Z_lt_le_dec x (ac_sp F - 4096)) as [XL|XH].
      - left. subst W5. cbn [outside]. rewrite NB5, SW5.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. clear - XL Hx ALO AL AAB AB47.
        repeat split; try exact I; Z.div_mod_to_equations; lia.
      - right. assert (XR : 0 <= x < 2 ^ 64) by (clear - Hx AAB AB47 ALO AL; lia).
        assert (M5 : m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None).
        { apply MAP5. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XR. lia. }
        rewrite (MUc5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)).
        + destruct (m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) as [b|]; [exists b; reflexivity| contradiction].
        + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact XR. cbn [outside]. split; [| exact I].
          clear - XH SB4 ALO ALS AL. unfold ARM_STACK_A in *. lia. }
    pose proof (au24_vplA F AOK) as VPL.
    assert (V45 : VmCells.VAT psegs m45 (V_A F) c4).
    { unfold VmCells.VAT in *. eapply rw_cells_transport; [exact V4| exact MUa5| exact WMa5|]. rewrite VmCells.vcells_size.
      apply DW5; unfold V_A, A_V_OFF, A_V_SIZE, VmCells.VSIZE, AB.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, ARM_STACK_A in *;
        clear - VPL ALO ALS AL AH AAB AB47; Z.div_mod_to_equations; lia. }
    assert (DIMG5 : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAU.img_hi -> 0 <= n0 -> disjoint_from W5 A0 n0).
    { intros A0 n0 H1 H2 H3. apply DW5; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *;
        clear - H1 H2 H3 AL ALO ALS; Z.div_mod_to_equations; lia. }
    assert (SO45 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m45 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s))
      by (eapply (AH.stdout_file_munchA W5 m4 m45); [exact SO4| exact MUa5| exact WMa5| |]; apply DIMG5; lia).
    assert (SCR45 : scratch_okA m45 d3 LA3).
    { eapply (AH.scratch_okA_munchA W5 m4 m45 d3 d3 LA3); [exact SCR4| reflexivity| exact MUa5| exact WMa5| | | | |].
      1-4: apply DIMG5; lia.
      intros [[p0 A0] k0] Hb. unfold ab3_addr, ab3_size. cbn [fst snd].
      pose proof (AM.blkA_range AI _ _ _ F LA3 LBL3 m4 (p0, A0, k0) HP4
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (BK0 & _ & BT0).
      unfold ab3_addr, ab3_size in BK0, BT0. cbn [fst snd] in BK0, BT0.
      unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK0.
      apply DW5; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *;
        clear - BK0 BT0 AL AH ALO ALS AAB AB47; Z.div_mod_to_equations; lia. }
    assert (SZ45 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m45 (ac_sp F) ARM_STACK_A).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
      assert (LOW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m45 (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 4096)).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m4 (ac_sp F - ARM_STACK_A) ARM_STACK_A
                      (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 4096)
                      ltac:(clear - ALO ALS AL; unfold ARM_STACK_A in *; lia) ltac:(clear; lia) ltac:(clear; unfold ARM_STACK_A; lia)
                      ltac:(clear; lia) ltac:(clear - AAB AB47; unfold ARM_STACK_A in *; lia) SZ04) as W0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in W0 |- *.
        eapply bytes_at_transport; [exact W0| exact MUa5|]. rewrite repeat_length.
        rewrite AM.nshz_val by (clear - ALO ALS AL; unfold ARM_STACK_A in *; lia). rewrite AM.shadow_of_div.
        apply DW5; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, ARM_STACK_A in *;
          clear - S8 ALO ALS AL; Z.div_mod_to_equations; lia. }
      assert (MID : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m45 (ac_sp F - 4096) 4096).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, u8ro in SZW5 |- *.
        eapply bytes_at_transport; [exact SZW5| exact MUc5|]. rewrite repeat_length.
        cbn [disjoint_from]. split; [| exact I]. rewrite NB5, SW5.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, AB.ablk, AB.KLS, AB.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        clear - S8 ALO ALS AL AH SB4 FBr FSr AAB AB47. unfold ARM_STACK_A in *. Z.div_mod_to_equations. lia. }
      replace ARM_STACK_A with ((ARM_STACK_A - 4096) + 4096) by lia.
      replace (ac_sp F - (ARM_STACK_A - 4096 + 4096)) with (ac_sp F - ARM_STACK_A) by lia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app;
        [ clear - ALO ALS AL; unfold ARM_STACK_A in *; lia | unfold ARM_STACK_A; lia | lia
        | clear - S8; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
        | clear - S8; unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
        | clear - AAB AB47; unfold ARM_STACK_A in *; lia | exact LOW |].
      replace (ac_sp F - ARM_STACK_A + (ARM_STACK_A - 4096)) with (ac_sp F - 4096) by lia. exact MID. }
    assert (WA5 : AM.warmA F W5 []).
    { subst W5.
      apply AM.warmA_cons_stk; [clear - ALS; unfold ARM_STACK_A in *; lia| lia|].
      apply AM.warmA_cons_stksh; [| | apply AM.warmA_nil]; rewrite ?NB5, ?SW5, ?AM.shadow_of_div;
        unfold ARM_STACK_A in *; clear - S8 ALO ALS AL; Z.div_mod_to_equations; lia. }
    assert (MO45 : AM.MemInvAo LIB hp AI glob_shzA F RNG4 d3 s m45 c4 LA3 LBL3 errv3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.minvo_frameK LIB hp AI glob_shzA).
      all: first [ exact LRF | exact LRV | exact GSF | exact ACIF | exact ACIB | exact MO4 | exact AOKs
                 | exact MUa5 | exact WMa5 | exact WA5 | exact MI45 | exact STK45 | exact SO45
                 | exact SZ45 | exact SCR45 | exact V45 | (intros iv []) ]. }
    assert (P445 : presFA AI F (winVA F) m4 m45)
      by exact (AM.presF_armA AI F RNG4 s LA3 LBL3 m4 m45 W5 [] HP4 AOKs MUa5 WMa5 WA5 (fun iv H => match H with end)).
    assert (BW5 : BA.bandA F [(ac_fr F + 256, ac_fr F + 256 + 112)]).
    { constructor; [left; cbn [fst snd]; lia| constructor]. }
    pose proof (BA.minvo_bandA LIB hp AI glob_shzA LRF GSF F RNG4 d3 s m45 m5 c4 LA3 LBL3 errv3 _ MO45 AOKs MUb5 WMb5 BW5 MI5)
      as MO5.
    pose proof (presFA_band24 F RNG4 s LA3 LBL3 m4 m45 m5 _ HP4 AOKs MUb5 WMb5 BW5
                  ltac:(constructor; [cbn [fst snd]; intros y Hy; left; lia| constructor])) as P455.
    assert (CC5 : rw_cells psegs m5 (ac_fr F + 400) [CB 48 jc]).
    { eapply rw_cells_transport; [| exact MUb5| exact WMb5|].
      - eapply rw_cells_transport; [exact CC4| exact MUa5| exact WMa5|]. cbn [cells_size csize].
        apply DW5; unfold AB.ablk, AB.KLS, AB.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, ARM_STACK_A in *;
          clear - FBr FSr SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 ALO ALS AL AH AAB AB47 S8; Z.div_mod_to_equations; lia.
      - cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
    assert (PF05 : presFA AI F (winA24 F) m m5).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF04|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [| exact P455].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact P445].
      intros x X. left. exact X. }
    (* ---- what the hook stores (W24.au24_s4) read at m5 ---- *)
    pose proof MO5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5
                       & SPC5 & MI5' & STK5 & AUX5 & RTC5 & SZ05 & SW5' & SHZV5 & GLOB5 & VH5 & PEN5).
    destruct LR5 as (HA5 & (STA5 & FAR5) & _).
    pose proof SCR5 as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1' & B2' & B3' & B4' & k1 & k2 & k3 & ELA5
                        & CIN5 & COUT5 & CDICT5 & CWIN5 & K1 & K2 & K3).
    assert (B4R : AB.ablk B4' (B4' + 32784) /\ B4' + 32784 <= ATOP).
    { pose proof (AM.blkA_range AI _ _ _ F LA3 LBL3 m5 (q4, B4', 32784) HP5
                    ltac:(apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right;
                          left; reflexivity)) as (R1 & R2 & R3).
      unfold ab3_addr, ab3_size in *; cbn [fst snd] in *. split; [exact R1| lia]. }
    pose proof (slot_carryA F m m5 64 _ AOK S1SP PF05 ltac:(lia) SL64) as S64.
    pose proof (slot_carryA F m m5 408 _ AOK S1SP PF05 ltac:(lia) SL408) as S408'.
    rewrite S1SP in S64, S408'.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.far_base as (FRB & _).
    (* st's hook words at m5: memset's zeros, cut [64; 16; 32], the middle as two words *)
    change (Z.to_nat 112) with 112%nat in STZ5.
    pose proof (rw_cells_split_CB psegs m5 (ac_fr F + 256) [] 112 _ [] [64%nat; 16%nat; 32%nat] STZ5 eq_refl) as STZ3.
    cbn [app mk_CB_cells] in STZ3.
    pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m5 (ac_fr F + 256) [CB 64 _] _) STZ3))
      as STZ2.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m5 _ [CB 16 _] _) STZ2)) as HKW0.
    match type of HKW0 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 320) in HKW0 by (cbn; lia) end.
    match type of HKW0 with rw_cells _ _ _ [CB 16 ?j] =>
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.rw_cells_cb_wordsA m5 (ac_fr F + 320) [] 2 j [] HKW0) as HKW end.
    cbn [app] in HKW.
    exact (inf_back_AU_c03 F RNG d s t1 s0 a0 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP8 FP9 SB0 SBB EBND m1 WM1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV DK1 BR m3 WM3 ED1 FV DK2 WM13 LA3 LBL3 errv3 SL16 SL24 SL72 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 FR4 fc4 m4 c4 FRM4 EH4 EA4 DK3 MF3 DI3 INBL INBB BI4 WM4 IB14 IB24 IB34 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1 jl LOC BST4 FR0 FR8 ZST4 WM04 WB4 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 m5 MU5 WM5 MI5 m45 MUa5 WMa5 MUb5 WMb5 WMc5 S8 NB5 SW5 DW5 VPL MO5 CC5 PF05 HP5 FAR5 IB15 IB25 IB35 LA0' q1 q2 q3 q4 B1' B2' B3' B4' ELA5 CWIN5 B4R S64 S408' FRB STZ3 STZ2 HKW).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma inf_back_AU_c01 :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : ModelA.PStateA),
    forall (t0 t1 t2 s0 a0 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (S1SP : ac_s1 F = ac_sp F),
    forall (S1TOP : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (FP : fpA F RNG),
    forall (c : VmCells.vmc),
    forall (PSL : pslotsA F m),
    forall (PSC : pscratchA F m),
    forall (DI : ArmSpecA.dinv d),
    forall (RM : ArmSpecA.arm_room d),
    forall (PROG0 : 0 < Prelim.zlength (DState.d_prog d)),
    forall (RESVOK : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : DState.d_n_ok d < DState.d_budget d),
    forall (NLE : DState.d_n_liberr d < DState.d_budget d),
    forall (NSK : DState.d_n_skip d < DState.d_budget d),
    forall (NB0 : DState.d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (AOKs : actx_siteA F),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (MO : A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    let d1 : DS := (A_hsiteA.choiceDA 8 d).2 in
    let d2 : DS := (ArmKit25A.flagD d1).2 in
    forall (ET : DState.d_t d2 = DState.d_t d),
    forall (V : VmCells.VAT psegs m (V_A F) c),
    forall (ZIO : zt_in_ok (DState.d_t d) = true),
    forall (ZOO : zt_out_ok (DState.d_t d) = true),
    forall (ZDO : zt_dict_ok (DState.d_t d) = true),
    forall (ZWO : zt_win_ok (DState.d_t d) = true),
    forall (REL' : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF' : VmRepA.vm_wf d),
    forall (HP : AHEAPa (ac_L F) RNG (ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + Prelim.zlength (DState.d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + Prelim.zlength (DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (FP1 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FP2 : ExecF.rng RNG (ShadowA.shadow_of (ac_lo F)) (ShadowA.shadow_of (ABase.al_top (ac_L F)) - ShadowA.shadow_of (ac_lo F))),
    forall (FP3 : ExecF.rng RNG 65536 (AddrAU.seg3_hi - 65536)),
    forall (FP4 : ExecF.rng RNG (ShadowA.shadow_of 65536) (ShadowA.shadow_of AddrAU.seg3_hi - ShadowA.shadow_of 65536)),
    forall (FP6 : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FP7 : ExecF.rng RNG (ShadowA.shadow_of (V_A F)) (Z.of_nat (ShadowA.nshz (V_A F) A_V_SIZE))),
    forall (FP8 : ExecF.rng RNG (ac_fr F) 2048),
    forall (FP9 : ExecF.rng RNG (ShadowA.shadow_of (ac_fr F)) 256),
    forall (SB0 : 0 <= ShadowA.shadow_of (ac_fr F)),
    forall (SBB : ShadowA.shadow_of (ac_fr F) + 256 <= 2 ^ 64),
    forall (BST : rw_cells psegs m (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_closed)),
    forall (EBND : ASpFrame.fkband_cells = W24.ib_cells (firstn 28 ASpFrame.fkband_sh) ++ W24.ib_cells W24.ib_sh_closed ++ W24.ib_cells (skipn 52 ASpFrame.fkband_sh)),
    forall (m1 : mem),
    forall (MU1 : munch [(ShadowA.shadow_of (ac_fr F) + 32, ShadowA.shadow_of (ac_fr F) + 56)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (BST1 : rw_cells psegs m1 (ShadowA.shadow_of (ac_fr F) + 32) (W24.ib_cells W24.ib_sh_open)),
    forall (PRE : U_u8.u8_pre (V_A F) c (Stdio.to_bytes (DState.d_prog d))),
    forall (r : Z),
    forall (RVA : LayoutA.amem_rng (V_A F) VmCells.VSIZE),
    forall (RPA : LayoutA.amem_rng (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (VIM' : AddrAU.seg3_hi <= V_A F),
    forall (PL0 : 0 < VmCells.mv_prog_len c),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (ATR : atraces_okA (ac_L F)),
    forall (E1 : VmCells.mv_prog c = ac_pay F),
    forall (E2 : VmCells.mv_prog_len c = Prelim.zlength (DState.d_prog d)),
    forall (E3 : VmCells.mv_pc c = DState.d_pc d),
    forall (E4 : VmCells.mv_op_off c = DState.d_op_off d),
    forall (E5 : VmCells.mv_frame_end c = DState.d_fe d),
    forall (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F /\ ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (Ab nb : Z),
    forall (EAb : ab3_addr (ac_buf F) = Ab),
    forall (Enb : ab3_size (ac_buf F) = nb),
    forall (A16b : Ab mod 16 = 0),
    forall (ABKb : AddrAU.seg3_hi <= Ab /\ Ab + nb <= (addr! AB.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Ab /\ Ab + nb <= ATOP),
    forall (RPS : ExecF.rng RNG (ShadowA.shadow_of (VmCells.mv_prog c)) (Z.of_nat (ShadowA.nshz (VmCells.mv_prog c) (VmCells.mv_prog_len c)))),
    forall (AFR : LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)),
    forall (VAP : V_A F + A_V_SIZE <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= V_A F),
    forall (PLEN : Z.of_nat (length (Stdio.to_bytes (DState.d_prog d))) = VmCells.mv_prog_len c),
    forall (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c),
    forall (SAP : ac_sp F <= ShadowA.shadow_of (ac_fr F) + 32 \/ ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F),
    forall (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)),
    forall (SBLO : ShadowA.SHB <= ShadowA.shadow_of (ac_fr F)),
    forall (VLO : V_A F + A_V_SIZE <= ATOP),
    forall (y1 y11 y12 y13 y14 y15 : word),
    forall (m2 : mem),
    forall (MU2 : munch [(V_A F + 16, V_A F + 24); (ac_sp F - 16, ac_sp F)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (MI2 : mem_inv psegs m2),
    forall (V2 : VmCells.VAT psegs m2 (V_A F) (VmCells.set_pc c (U_u8.u8_pc c))),
    forall (PB2 : u8ro psegs m2 (VmCells.mv_prog c) (Stdio.to_bytes (DState.d_prog d))),
    forall (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (SHB2 : ShadowA.shbase_ok psegs m2),
    forall (SZV2 : ShadowA.shz0 psegs m2 (V_A F) VmCells.VSIZE),
    forall (SZP2 : ShadowA.shz psegs m2 (VmCells.mv_prog c) (VmCells.mv_prog_len c)),
    forall (UV : (A_hsiteS.u8DA d).1 = U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d))),
    forall (REL1 : VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) (A_hsiteS.u8DA d).2 (VmCells.set_pc c (U_u8.u8_pc c))),
    forall (WF1 : VmRepA.vm_wf (A_hsiteS.u8DA d).2),
    forall (DK1 : AKitDefs.dkeepA d (A_hsiteS.u8DA d).2),
    forall (BR : 0 <= U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)) < 256),
    ExecF.evtF psegs RNG (fun ms' : machine_state => ImplA.implMDA RNG (DslMonad.bindD (ZArmsD.stageD SC_IN K_ZBUF) (fun inb : list Z => DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackInit_m hk zstrm0 (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) false)) (fun r0 : option inflate_state * zstrm * Z => match r0 with | (Some st, z1, rc0) => if negb (rc0 =? Z_OK) then DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) else DslMonad.bindD DslPrimD.tget (fun t7 : zt => DslMonad.bindD (DslPrimD.tput (zt_set_win t7 (InfBack.ibr_win (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb))))) (fun _ : unit => DslMonad.bindD (ZHooksD.zliftD (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.req_fa ZHooksD.G0 (fun hk : zhooks ZHooksD.zghost => InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb))) z1)) (fun '(_, rce) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ (Prelim.zlength inb) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (if (ArmKit25A.flagD d1).1 then 1 else 0) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ (InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rce ++ nl)) (fun _ : unit => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))) ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))) ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb)))) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))) ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb)))) ++ nl)) (fun _ : unit => DslPrimD.ret (if InfBack.ibr_rc (if (ArmKit25A.flagD d1).1 then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Prelim.zlength inb)) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)))))) | (None, _, rc0) => DslMonad.bindD (DslZlibD.znote ModelA.psa_so ModelA.set_so_psa (DslBytes.s (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii false true true false false true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false false false false true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true false true false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true false true true true false) (String.String (Ascii.Ascii false true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))))))) ++ sdecZ (8 + Z.of_N (A_hsiteA.choiceDA 8 d).1) ++ DslBytes.s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ rc0 ++ nl)) (fun _ : unit => DslPrimD.ret DSL_LIBERR) end)) d2) s (fun (p : Z * DS) (s' : ModelA.PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ExecF.evtF psegs RNG' (fun ms'' : machine_state => AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz RTlsA.RATP_A) s0 (tt, ASpPure.account_funA (Z.of_N 24) p.1 p.2) s' RNG' ms'') ms'0) ms') (MS (mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_sp F)) (wz (U_u8.u8_val c (Stdio.to_bytes (DState.d_prog d)))) y11 y12 y13 y14 y15 a6 a7 s2 s3 (wz (V_A F + 192)) (wz (ac_fr F + 160)) (wz (Z.of_N 24)) (wz (ShadowA.shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6) FR (wz W24.AU_IB_RET_U8) fc None m2 (seg_rom psegs)).
  Proof.
    intros F RNG d s t0 t1 t2 s0 a0 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 FRM AOKs LA LBL errv MO d1 d2 ET V ZIO ZOO ZDO ZWO REL' WF' HP IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP6 FP7 FP8 FP9 SB0 SBB BST EBND m1 MU1 WM1 MI1 BST1 PRE r RVA RPA VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb RPS AFR VAP PLEN PAP SAP BFA SBLO VLO y1 y11 y12 y13 y14 y15 m2 MU2 WM2 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2 UV REL1 WF1 DK1 BR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ==== + 0x1068: s3 = b ; a0 = V ; jal dsl_flag (W24.au24_s1) ==== *)
    eapply (W24.au24_s1 FR fc (ac_sp F) (V_A F) (ac_fr F)); [exact BR|].
    (* ==== dsl_flag (the AU site sites/au/dsl_flag_specA_r2), back at + 0x1074 ==== *)
    assert (FOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_ok
                    (VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c))).
    { pose proof REL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_ok.
      cbn [VmCells.mv_bits VmCells.mv_nbits VmCells.set_pc]. rewrite EB, ENB.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_bits _ WF')| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_nbits _ WF')]. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { apply (dsl_flag_specA_r2 RNG (ac_sp F) (V_A F) (VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c))
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))
               (ac_lo F) m2 FR fc);
        [ exact V2 | exact PB2 | exact MI2
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre_next _ c _ PRE) | exact FOK | exact ST2
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VLO ALO ALS; unfold VmCells.VSIZE, A_V_SIZE, ARM_STACK_A in *; lia
        | exact (proj1 PGF) | exact PL0 | exact SHB2 | exact SZV2 | exact SZP2 | exact RVA | exact RPA | exact VIM'
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact (proj2 PGF) | exact RPS ]. }
    intros ms3 PO3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_postA in PO3.
    destruct PO3 as (z1 & z5 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3 & SHB3 & SZV3 & SZP3).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_FLAG)
      by (clear; unfold W24.AU_IB_RET_FLAG; cbn; lia).
    (* ---- the model against the machine after the two reads: d1 = u8's state, d2 = flag's; c1, c3 the VM records ---- *)
    assert (ED1 : d1 = snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d)).
    { unfold d1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d); reflexivity. }
    rewrite <- ED1 in REL1, WF1, DK1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flag_sim hp (ac_pay F) (ac_cfg F) d1
                  (VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c)) REL1 WF1) as (FV & REL2 & WF2 & DK2).
    fold d2 in FV, REL2, WF2, DK2.
    rewrite (proj1 DK1) in FV, REL2.
    (* ---- the invariant at m1 across the band write (ArmBandA), then at m3 across the two reads ---- *)
    (* the band shadow write changed st's and c's runs only (the redzone between them stays f2) *)
    assert (MU1' : munch [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46);
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)] m m1).
    { apply (gap_keepA m m1 _ W24.ib_sh_closed W24.ib_sh_open BST BST1 (or_introl eq_refl) (or_intror eq_refl));
        [| clear - SBB; lia| exact MU1].
      clear - SBLO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia. }
    assert (BW1 : BA.bandA F [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46);
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50,
                               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)]).
    { constructor; [right; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]. }
    assert (WU1 : Forall (fun iv : Z * Z => forall y, fst iv <= y < snd iv -> U24 F y)
                    [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32,
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 46);
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 50,
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56)]).
    { constructor; [cbn [fst snd]; intros y Hy; right; right; left; exact Hy|].
      constructor; [cbn [fst snd]; intros y Hy; right; right; right; exact Hy| constructor]. }
    pose proof (BA.minvo_bandA LIB hp AI glob_shzA LRF GSF F RNG d s m m1 c LA LBL errv _ MO AOKs MU1' WM1 BW1 MI1) as MO1.
    assert (MU13 : munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_sp F - 64, ac_sp F)] m1 m3).
    { eapply munch_trans; [| exact MU3]. eapply munch_weaken; [| exact MU2].
      intros x (H1 & H2 & H3 & _). cbn [outside]. split; [exact H1|]. split; [lia| exact I]. }
    assert (WM13 : wmono psegs m1 m3) by (eapply wmono_trans; eassumption).
    set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_vmc
                 (VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))) in *.
    destruct (au24_minv_readsA F RNG d d2 s m1 m3 c c3 LA LBL errv AOK MO1 MU13 WM13 MI3 ST3 V3 REL2 WF2
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.dkeepA_trans _ _ _ DK1 DK2)
                ltac:(subst c3; destruct c; reflexivity) ltac:(subst c3; destruct c; reflexivity))
      as (MC3 & PF13).
    destruct (proj1 (AM.MemInvAc_iff LIB hp AI glob_shzA F RNG d2 s m3 c3) MC3) as (LA3 & LBL3 & errv3 & MO3).
    (* ---- presFA from m to m3 over winArmShA (the band write, then the reads' windows) ---- *)
    pose proof (presFA_band24 F RNG s LA LBL m m m1 _ HP AOKs MU1' WM1 BW1 WU1) as PF01.
    assert (PF03 : presFA AI F (winA24 F) m m3).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF01|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PF13].
      intros x X. left. exact X. }
    (* ---- the slots at m3 ---- *)
    destruct (au24_slotsA F m PSL) as (SL16 & SL24 & SL64 & SL72 & SL368 & SL408 & SL440 & SL472).
    pose proof (slot_carryA F m m3 440 _ AOK S1SP PF03 ltac:(lia) SL440) as S440.
    pose proof (slot_carryA F m m3 408 _ AOK S1SP PF03 ltac:(lia) SL408) as S408.
    rewrite S1SP in S440, S408.
    (* ---- sc_in's and sc_win's cells at m3 (MO3's scratch layer) ---- *)
    pose proof MO3 as (_ & _ & _ & _ & SCR3 & HP3 & _).
    destruct SCR3 as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT & CDICT
                      & CWIN & J1 & J2 & J3).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (SBI & SBO & SBD & SBW).
    assert (A1R : AddrAU.img_hi <= A1 /\ A1 + 8208 <= ATOP).
    { pose proof (AM.blkA_range AI _ _ _ F LA3 LBL3 m3 (p1, A1, 8208) HP3
                    ltac:(apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right;
                          right; right; right; left; reflexivity)) as (R1 & R2 & R3).
      unfold ab3_addr, ab3_size, AB.ablk, AB.AIMG_HI, AB.KLS in *; cbn [fst snd] in *; lia. }
    assert (A4R : AddrAU.img_hi <= A4 /\ A4 + 32784 <= ATOP).
    { pose proof (AM.blkA_range AI _ _ _ F LA3 LBL3 m3 (p4, A4, 32784) HP3
                    ltac:(apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right;
                          left; reflexivity)) as (R1 & R2 & R3).
      unfold ab3_addr, ab3_size, AB.ablk, AB.AIMG_HI, AB.KLS in *; cbn [fst snd] in *; lia. }
    (* ==== + 0x1074: s2 = fl ; sc_in / sc_win non-NULL ; stage_bytes(V, sc_in's buffer, 8192, K_ZBUF) (W24.au24_s2) ==== *)
    eapply (W24.au24_s2 FR fc (ac_sp F) (V_A F) (ac_fr F) _ RNG m3
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2.flag_val
                 (VmCells.set_pc c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c))
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)))
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE (A1 + 16) (A4 + 16)).
    1: { rewrite <- FV. destruct (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)); cbn; lia. }
    1: exact BR.
    1-2: clear - ALO ALS AAB AB47 AL; unfold ARM_STACK_A in *; lia.
    1-4: clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE,
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE; lia.
    1-2: clear - A1R A4R AH; lia.
    1: exact MI3.
    1: exact S440.
    1: rewrite SBI; exact CIN.
    1: exact S408.
    1: rewrite SBW; exact CWIN.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: rewrite SBI; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP3| clear; lia].
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - S1SP S1TOP ALO ALS; unfold ARM_STACK_A in *; lia].
    1: rewrite SBW; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP3| clear; lia].
    1: { intros [E|E]; exfalso; clear - E A1R A4R; lia. }
    intros DIN DWIN. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the model's facts at d2 the stage site asks ---- *)
    assert (DI1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d1).
    { rewrite ED1. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_cur _
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)) as (_ & LE & _).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_dinv _ _
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep d) LE DI). }
    assert (DI2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD_dinv d1 DI1).
    assert (PROG2 : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))
      by (rewrite (proj1 DK2), (proj1 DK1); exact PROG0).
    (* ==== inb <- stage SC_IN K_ZBUF (the AU site stage_siteAo_r2 at i = 0, D = sc_in's buffer A1 + 16) ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD at 1.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    { eapply (stage_siteAo_r2 F RNG d2 s m3 c3 LA3 LBL3 errv3 0%nat (A1 + 16) K_ZBUF (ac_sp F));
        [ exact AOKs | exact FP | exact MO3 | exact DI2 | exact PROG2 | clear; lia | exact CIN | clear - A1R AH; lia
        | right; reflexivity
        | clear; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.STAGE_STACK_A, ARM_STACK_A; lia
        | clear; lia | clear - A32; Z.div_mod_to_equations; lia | vm_compute; reflexivity | exact FRM ]. }
    intros [inb d3] s4 RNG4 ms4 (LE4 & -> & PO4).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_postAo in PO4.
    cbv beta iota zeta in PO4.
    destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m4 & c4
                     & -> & FRM4 & MO4 & EH4 & EA4 & DK3 & MF3 & DI3 & INBL & INBB & BI4 & PF34 & MU4 & WM4).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_STAGE)
      by (clear; unfold W24.AU_IB_RET_STAGE; cbn; lia).
    assert (PF04 : presFA AI F (winA24 F) m m4).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_trans AI); [exact PF03|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI); [| exact PF34].
      intros x X. left. exact X. }
    pose proof (slot_carryA F m m4 72 _ AOK S1SP PF04 ltac:(lia) SL72) as S72. rewrite S1SP in S72.
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                       & SPC4 & MI4 & STK4 & AUX4 & RTC4 & SZ04 & SW4 & SHZV4 & GLOB4 & VH4 & PEN4).
    assert (CAPV : Z.of_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.scr_capA 0) = 8192) by reflexivity.
    rewrite CAPV in INBL, MU4.
    assert (NR4 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength inb < 2 ^ 64).
    { clear - INBL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia. }
    (* ---- the frame's place, and the sc_in block apart from it ---- *)
    destruct (BA.frA_facts F AOKs) as (cf & INFr & FSr & FBr & F8r).
    pose proof (BA.shbA_bounds F AOKs) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8).
    assert (BK1 : AB.ablk A1 (A1 + 8208) /\ (A1 + 8208 <= ac_fr F \/ ac_fr F + AF.fk_fsize cf <= A1)).
    { assert (INH : In (to_ablock (p1, A1, 8208)) (AM.LBa F LA3 LBL3)).
      { apply AM.In_LBa_l. apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right.
        right; right; right; left; reflexivity. }
      pose proof (AM.blkA_range AI _ _ _ F LA3 LBL3 m3 (p1, A1, 8208) HP3
                    ltac:(apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right;
                          right; right; right; left; reflexivity)) as (R1 & R2 & R3).
      pose proof (AMI.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INH (AM.In_LBa_fk F LA3 LBL3 _ INFr) ltac:(discriminate)) as DB.
      cbn [AB.ab_addr AB.ab_size to_ablock fst snd] in DB. unfold ab3_addr, ab3_size in R1. cbn [fst snd] in R1.
      split; [exact R1| lia]. }
    exact (inf_back_AU_c02 F RNG d s t1 s0 a0 s3 s9 m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 AOKs ET V ZIO ZOO ZDO ZWO IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP8 FP9 SB0 SBB EBND m1 MU1 WM1 BST1 r VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb AFR VAP PLEN PAP SAP BFA SBLO VLO m2 WM2 UV DK1 BR m3 WM3 ED1 FV DK2 MU13 WM13 LA3 LBL3 errv3 SL16 SL24 SL64 SL72 SL408 SL440 SL472 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 ELA SBI SBO SBD SBW A1R A4R DIN DWIN PROG2 inb d3 RNG4 LE4 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR4 fc4 m4 c4 FRM4 MO4 EH4 EA4 DK3 MF3 DI3 INBL INBB BI4 MU4 WM4 PF04 S72 V4 SCR4 HP4 SO4 IB14 IB24 IB34 MI4 STK4 RTC4 SZ04 CAPV NR4 cf INFr FSr FBr F8r SB1 SB2 SB3 SB4 SB5 SB6 SB7 SB8 BK1).
  Qed.

  Theorem inf_back_AU : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 24%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MIc)
      as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    (* ==== the accounting after the op: accountD = modify account_funA (AU_A21's form) ==== *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIB hp AI glob_shzA F 24 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 24) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret. exact H. }
    (* ==== the op: dtD_step 24 = zstepD 24 = op_inf_back ==== *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 24%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 24%N d) with (zstepD 24%N d) end.
    rewrite Z24. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_inf_back.
    unfold arm_regsA. rewrite <- AU24_ENTRY_arm.
    (* ==== the model's head: wbc <- dsl_choice 8 ; prefeed <- dsl_flag (pointwise evaluations) ==== *)
    eapply (implMDA_bind_evalAU RNG _ _ d (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d))
              (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d)) s);
      [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA;
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d); reflexivity | ].
    cbv beta.
    set (d1 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8 d)).
    eapply (implMDA_bind_evalAU RNG _ _ d1 (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1))
              (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)) s);
      [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.dsl_flag_run;
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1); reflexivity | ].
    cbv beta zeta.
    set (d2 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.flagD d1)).
    (* t <- zget ; sc_in and sc_win are granted (scratch_okA) *)
    eapply (implMDA_bind_evalAU RNG _ _ d2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d2) d2 s); [reflexivity|].
    cbv beta.
    assert (ET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)
      by exact (flag_choice_dt d).
    pose proof MO as (V & REL & WF & CH & SCR & _). pose proof SCR as (ZIO & ZOO & ZDO & ZWO & _).
    rewrite ET, ZIO, ZWO. cbn [andb negb].
    (* ---- the facts of the invariant and the footprint ---- *)
    pose proof MO as (V' & REL' & WF' & CH' & SCR' & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof FP9 as (SB0 & SBB & _).
    (* ---- the locals band's shadow: st.i / c.i's 24 bytes at shadow_of F + 32 (pscratchA) ---- *)
    pose proof PSC as (_ & _ & _ & _ & _ & BAND & _).
    assert (EBND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
                   = W24.ib_cells (firstn 28 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh)
                     ++ W24.ib_cells W24.ib_sh_closed
                     ++ W24.ib_cells (skipn 52 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh))
      by reflexivity.
    rewrite EBND in BAND.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m _ _ _)) in BAND. destruct BAND as [BLO BAND].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app psegs m _ _ _)) in BAND. destruct BAND as [BST BHI].
    change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                        (W24.ib_cells (firstn 28 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_sh)))) with 28 in BST, BHI.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4 + 28)
      with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32) in BST, BHI by lia.
    (* ==== + 0x1010: st.i / c.i's shadow f8 -> 00 ; a0 = V ; jal dsl_u8 (W24.au24_s0) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    rewrite S1SP.
    eapply (W24.au24_s0 FR fc (ac_sp F) (V_A F) (ac_fr F));
      [ clear - SB0; lia | clear - SBB; lia | exact MEMI | exact BST
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP9| clear; lia] | ].
    intros m1 MU1 WM1 MI1 BST1.
    (* ---- the read's facts at m (ArmReadA.rd_pre_ofA; 11-15 A24A l.1222) and the program's footprint (l.1236-1250) ---- *)
    destruct ROOM as (RM & PROG0).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOKs MIc PROG0)
      as (WFC & PRE & PB & SHB0' & SZV & SZP & RVA & RPA & VIM' & PL0).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF23 & ATR).
    pose proof REL' as (E1 & E2 & E3 & E4 & E5 & _).
    assert (PGF : VmCells.mv_prog c + VmCells.mv_prog_len c <= ac_lo F
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (VmCells.mv_prog c) (VmCells.mv_prog_len c)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                    (in_or_app _ _ _ (or_introl INB))) as (BKb & BSb & BTb).
      destruct (ac_buf F) as [[pbuf Abuf] nbuf] eqn:EBUF.
      unfold ab3_addr, ab3_size in BKb, BSb, BTb, IB1, IB3. cbn [fst snd] in BKb, BSb, BTb, IB1, IB3.
      assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pbuf) Abuf nbuf)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)).
      { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pbuf) Abuf nbuf)
          with (to_ablock (pbuf, Abuf, nbuf)).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l. apply in_or_app. left. exact INB. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.blk_rng_subA AI _ _ _ _ _ pbuf Abuf nbuf
                    (VmCells.mv_prog c) (VmCells.mv_prog_len c) HP INBL) as RPG.
      rewrite E1, E2 in RPG |- *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
      split; [lia|]. apply RPG; lia. }
    (* the program's shadow in the footprint (AVfr_lib.vrd_factsA l.241-272, the input buffer's block by AI_block) *)
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb /\ Ab mod 16 = 0
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Ab (Ab + nb)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (nb + 7))).
    { clear - HP INB. assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
      destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. split; [reflexivity|]. split; [reflexivity|]. split; [exact A16|]. split; [exact ABK| exact BSRNG]. }
    destruct BUFF as (Ab & nb & EAb & Enb & A16b & ABKb & BSRNG).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABKb.
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (VmCells.mv_prog c))
                    (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (VmCells.mv_prog c) (VmCells.mv_prog_len c)))).
    { rewrite E1, E2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact BSRNG|].
      rewrite EAb in IB1, IB3. rewrite Enb in IB3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
      clear - A16b ABKb IB1 IB2 IB3 PROG0.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      rewrite ?Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* ---- the band write [SB + 32, SB + 56) lies apart from V (LayoutA.shadow_apart_or over the fake frame) ---- *)
    assert (AFR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (ac_fr F) (A_V_OFF + A_V_SIZE)).
    { destruct VLOC as (cfk & INF & VSZ).
      pose proof (FKA _ INF) as FB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB.
      apply amem_of_ablkA; [| unfold A_V_OFF, A_V_SIZE; lia].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub; [exact FB| lia| lia]. }
    assert (VAP : V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56 <= V_A F).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or (ac_fr F) (A_V_OFF + A_V_SIZE) (V_A F) A_V_SIZE
                    (ac_fr F + 256) AFR RV ltac:(unfold A_V_OFF, A_V_SIZE; lia)) as S1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or (ac_fr F) (A_V_OFF + A_V_SIZE) (V_A F) A_V_SIZE
                    (ac_fr F + 440) AFR RV ltac:(unfold A_V_OFF, A_V_SIZE; lia)) as S2.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in S1, S2 |- *.
      clear - S1 S2 FR32. unfold A_V_SIZE in *. Z.div_mod_to_equations. lia. }
    assert (V1 : VmCells.VAT psegs m1 (V_A F) c).
    { unfold VmCells.VAT in *. eapply rw_cells_transport; [exact V'| exact MU1| exact WM1|].
      rewrite VmCells.vcells_size. cbn [disjoint_from]. split; [| exact I]. unfold VmCells.VSIZE. unfold A_V_SIZE in VAP. lia. }
    (* the program (in the input buffer) and the run's stack apart from the band too *)
    pose proof PRE as (_ & _ & _ & _ & PLEN & _).
    assert (PAP : VmCells.mv_prog c + VmCells.mv_prog_len c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56 <= VmCells.mv_prog c).
    { (* by the memory map: LowMem lies below the shadow, HighMem above it (the band is the shadow of a client frame) *)
      clear - AFR RPA PL0. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, A_V_OFF, A_V_SIZE in *.
      Z.div_mod_to_equations. lia. }
    assert (PB1 : u8ro psegs m1 (VmCells.mv_prog c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact PB| exact MU1|].
      cbn [disjoint_from]. split; [| exact I]. rewrite PLEN. lia. }
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (ALM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (ac_lo F) (ac_sp F - ac_lo F)).
    { clear - AL ALO ALS AAB AB47. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB,
        ARM_STACK_A in *. lia. }
    assert (SAP : ac_sp F <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 32
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 56 <= ac_lo F).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or (ac_fr F) (A_V_OFF + A_V_SIZE)
                    (ac_lo F) (ac_sp F - ac_lo F) (ac_fr F + 256) AFR ALM ltac:(unfold A_V_OFF, A_V_SIZE; lia)) as S1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or (ac_fr F) (A_V_OFF + A_V_SIZE)
                    (ac_lo F) (ac_sp F - ac_lo F) (ac_fr F + 440) AFR ALM ltac:(unfold A_V_OFF, A_V_SIZE; lia)) as S2.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in S1, S2 |- *.
      clear - S1 S2 FR32 ALS. unfold ARM_STACK_A in ALS. Z.div_mod_to_equations. lia. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [| exact I]. lia. }
    (* the input buffer's block apart from target_run's fake frame (AI_blocks_disjoint; 11-15 fk_apart24 l.401) *)
    assert (BFA : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + (A_V_OFF + A_V_SIZE) <= ab3_addr (ac_buf F)).
    { destruct VLOC as (cfk & INF & VSZ).
      assert (NE : to_ablock (ac_buf F)
                   <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cfk) (ac_fr F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cfk))
        by (destruct (ac_buf F) as [[p A] n]; discriminate).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_introl INB)))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_fk _ _ _ _ INF) NE) as DJ.
      clear - DJ VSZ. destruct (ac_buf F) as [[p A] n]. cbn in DJ |- *. lia. }
    destruct SZP as (r & LST & SU).
    assert (SZP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m1 (VmCells.mv_prog c) (VmCells.mv_prog_len c)).
    { exists r. split; [exact LST|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact SU| exact MU1|].
      cbn [disjoint_from]. split; [| exact I].
      assert (NBv : Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes (VmCells.mv_prog c) (VmCells.mv_prog_len c) r))
                    = (VmCells.mv_prog c + VmCells.mv_prog_len c - 1) / 8 - VmCells.mv_prog c / 8 + 1).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz.
        rewrite length_app, repeat_length. cbn [length].
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - PL0 RPA.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng in RPA. Z.div_mod_to_equations. lia. }
      rewrite NBv. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      rewrite E1, E2 in *. rewrite EAb, Enb in BFA. rewrite EAb in IB1, IB3. rewrite Enb in IB3.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
      clear - BFA A16b FR32 IB1 IB2 IB3 PL0 ABKb. unfold A_V_OFF, A_V_SIZE in BFA. Z.div_mod_to_equations. lia. }
    (* the shadow base cells (image) and V's zero shadow (from SB + 60) ride through the band write *)
    assert (SBLO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; clear - AFR;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia).
    assert (SHB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok psegs m1).
    { destruct SHB0' as [G0 G1]. split.
      - eapply rw_cells_transport; [exact G0| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize]. split; [| exact I].
        left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia.
      - eapply rw_cells_transport; [exact G1| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize]. split; [| exact I].
        left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *. lia. }
    assert (SZV1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m1 (V_A F) VmCells.VSIZE).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport; [exact SZV| exact MU1|].
      cbn [disjoint_from]. split; [| exact I]. right.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold V_A, A_V_OFF.
      clear - FR32. Z.div_mod_to_equations. lia. }
    (* V (a fake frame: an ablk block, below ATOP) lies below the run's stack *)
    assert (VLO : V_A F + A_V_SIZE <= ATOP).
    { destruct VLOC as (cfk & INF & VSZ). pose proof (FKA _ INF) as FB.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FB.
      unfold V_A. clear - FB VSZ AL. unfold A_V_OFF, A_V_SIZE in *. lia. }
    (* ==== dsl_u8 (the AU site sites/au/dsl_u8_specA_r2), back at + 0x1068 ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { apply (dsl_u8_specA_r2 RNG (ac_sp F) (V_A F) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))
               (ac_lo F) m1 FR fc);
        [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact ST1
        | clear - ALS; unfold ARM_STACK_A in *; lia
        | clear - ALO; lia
        | right; clear - VLO ALO ALS; unfold VmCells.VSIZE, A_V_SIZE, ARM_STACK_A in *; lia
        | exact (proj1 PGF) | exact PL0 | exact SHB1 | exact SZV1 | exact SZP1 | exact RVA | exact RPA | exact VIM'
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact FP1| clear - TOP; lia]
        | exact FP3 | exact FP6 | exact FP7 | exact (proj2 PGF) | exact RPS ]. }
    intros ms2 (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W24.AU_IB_RET_U8)
      by (clear; unfold W24.AU_IB_RET_U8; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d c REL' WF') as (UV & REL1 & WF1 & DK1).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range c
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d))) as BR.
    exact (inf_back_AU_c01 F RNG d s t0 t1 t2 s0 a0 a6 a7 s2 s3 s9 t3 t4 t5 t6 FR fc m AOK S1SP S1TOP FP c PSL PSC DI RM PROG0 RESVOK NOK NLE NSK NB0 FRM AOKs LA LBL errv MO ET V ZIO ZOO ZDO ZWO REL' WF' HP IB1 IB2 IB3 FP1 FP2 FP3 FP4 FP6 FP7 FP8 FP9 SB0 SBB BST EBND m1 MU1 WM1 MI1 BST1 PRE r RVA RPA VIM' PL0 A32 ALO ALS AAB AB47 FR32 TOP FKR SMF3 UZ1 VIM VAB SMF0 ATR E1 E2 E3 E4 E5 PGF Ab nb EAb Enb A16b ABKb RPS AFR VAP PLEN PAP SAP BFA SBLO VLO y1 y11 y12 y13 y14 y15 m2 MU2 WM2 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2 UV REL1 WF1 DK1 BR).
  Qed.
End ArmAU24.

(** ---- the row statement, RA-1 EDITION 2 (                         ): taken AT THE AU INSTANCE
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA (AU_A21_proof's
   form). inf_back_AU above stays at the free srep / trep / hp; here it is used at the instance, and every Section hypothesis
   is the same statement as above, taken at that instance (the composition discharges it there). ---- *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
#[local] Abbreviation SDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA.
#[local] Abbreviation SIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA.
#[local] Abbreviation TRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA.
#[local] Abbreviation TFA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.

Section ArmAU24I.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  Hypothesis Z24 : zstepD 24%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_inf_back
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis LRF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis LRV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_vm_lawA LIBA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis GSF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_file_factA AI.
  Hypothesis ACIB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.aci_buf_factA AI.
  Hypothesis stage_siteAo_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.stage_siteAo_r2.stage_siteAo_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis zib_libA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zib_libA_r2.zib_libA_r2_stmt AI RESV.
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_flag_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.
  Hypothesis memsetA_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
  Hypothesis acct_post_clamp_r2A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Hypothesis IBTAB_A : forall m, mem_inv psegs m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_LENFIX_A 2048
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_DISTFIX_A 128
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.IB_ORDER_A 38
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m AddrAU.d_inflate_table__lbase 62
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m AddrAU.d_inflate_table__lext 62
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m AddrAU.d_inflate_table__dbase 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m AddrAU.d_inflate_table__dext 64.
  Hypothesis TFP : LRA.TREP_FP_A TRA TFA.
  Hypothesis TAR : LRA.TREP_ARENA_A TRA TFA.
  Hypothesis SDF : LRA.SREP_DEF_FRAME_A SDA.
  Hypothesis SIF : LRA.SREP_INF_FRAME_A SIA.
  Hypothesis TRF : LRA.TREP_FRAME_A TRA TFA.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, LRA.librepAx SDA SIA TRA TFA m d ps LA LBL HA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d ->
    LRA.librepAx SDA SIA TRA TFA m d' ps LA LBL HA.
  Hypothesis TREP_WIN_GET_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_GET_A TRA.
  Hypothesis TREP_WIN_SET_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_SET_A TRA TFA.
  Hypothesis TREP_WIN_TFP_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtWinA.TREP_WIN_TFP_A TFA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  (** the budget lift (ArmBudA.arm_stmtAxB_of0, as AU_A21_proof's BK21 / BKK21) *)
  Hypothesis BK24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.
  Hypothesis BKK24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.

  Theorem AU_A24_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A24.AU_A24_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A24.AU_A24_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK24| exact BKK24|].
    eapply inf_back_AU; eassumption.
  Qed.
End ArmAU24I.
