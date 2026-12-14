(*                           (I1 ZCL arms 1 / 2, owner          ; split by                                ;     accepted by
                    , home and names as here; INF_IMG ruled (A) glob_shzTopA): THE ZCL CLOSER at the r2 ASan instance
   AI := @ASpMachI.AI_I rc. No Section hypothesis: every premise is discharged by a PLACED lemma.
   PART 1: armsTH_Z, the premise ARMSTH of the placed                                  at the zc heap-read premise
   ZcHpA.HPZ AI_I, one placed arm theorem per mode, lifted by InflLoopTH6a.arm_stmtA0TH_of_T / _of_H (the recipe of        's
   D17b/DUA/Zi/A_infwDispI.ARMSTH_I at HPI, which r2 does not place, here at HPZ with r2's names: the heap arms' premise
   column by Zc/ZcHpmfA's HPZ forms with FrameShAI's laws at AHI_free; LEN / LEN_ by r2's J6A/InflA_LenA6a with
               's J6AF/IffspecF.inflate_fast_spec6aF_ok); loopTH_Z = inf_loop_simATH at it.
   PART 2: inflate()'s three cases at the instance (inflate_R_I / inflate_S_I / inflate_W_I) by the placed tops
   ZcInfRtopFA / ZcInfStopFA / ZcInfWJFA, their premises by placed instance lemmas (         's survey,             ),
   errno's and inflate's static tables' client rows (errci_I, aci_inf_I), HFKB (hfkb_I,         Sp/ZcLibI's proof).
   PART 3: ZCL_I : ZcStmtA.zc_libDA AI_I RESV GlobShzTopA.glob_shzTopA by the four placed zc mains and the placed hook
   dischargers (        Sp/ZcLibI.zc_libI's assembly, folded in here: one home,    ).
   No admitted proof, no axiom, no parameter. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA SmFk6a AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA FrameShAI FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require IfSpecF IffspecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4Sa InflA_LenWa Callee6iaF InflLoop6a InflLoopT6a
  InflLoopTH6a InflGzHdA15 InflGzExtA5 InflGzExtA4 InflGzNamA5 InflGzComA5 InflGzHcrcA4 InflG1DiA4 InflG1TdA6 InflG1ChA7
  InflG1LnA2 InflG1BdA1 InflA_StA2a InflA_CpA2a InflA_LenA6a InflA_LxA1a InflA_DiA4a InflA_DeA1a InflA_MtA2a InflA_LitA1a
  InflA_MemA InflA_TabR3a InflA_LlR6a InflA_ClR11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHpA ZcHpmfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpMachI.
(* part 2: the three cases' tops and their dischargers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog InflateInvC InflateInvW InflateInvCall HarnessFacts InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF Ck6aNcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ADslRanges.
(* part 3: ZCL's assembly *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA AsanCalleeF6a DeflInstWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA ZcHkStmtA ZcHkStmtIA ZcC2MainA ZcU2MainA ZcDEndA ZcIInitA
  ZcInfTopA ZcIEndA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdInitTopZcA2 ZdDeflW4TopA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA GlobShzItabA GlobShzImgA ASpMachFkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2StuckOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2FactsU ZcU2TotU ZcU2DtOkU ZcU2CarInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwMsgA.   (* MSGV, placed (       's text byte for byte) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcUwGDBA ZcInfRStmtA ZcInfSStmtA ZcInfWStmtA ZcInfRtopFA
  ZcInfStopFA ZcInfWJFA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZcCloseI () := KReplay.lz_vm "##xiC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A7SmOcc6aDstack_malloc_occ6a_2!t/g9FrameOccAB!t15!t/c5AsanW=AM!sz%iface5AHEAP!t$c2Sp8ASpMachI4AI_IK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!u/f:!u/&FkI8hfake2_II!w0h5ABase7alayout00C9!s|ULibA5ExecF9footprintI!snVSpec8AsanCtrl6astate00I!w&+4Init9Datatypes4list00!u~o6ablock00I45stdpp9bitvector;definitions2bv00!yU>N02!u+<6option!uN45Logic3and00C;!uIa7L!x<$A8amem_rngC!yBq_fake!szi;AFake!~F%6FAKESZ!v782eq!vQ/!}h60C56Stdlib6ZArith6BinInt1Z6modulo!~N@1!}\w3_I!w@o4ablk!u\<3add!u;f<GlobShzItabA;gs_itabTopA!t&f;!t&&TopA<glob_s!s3%!{WdShadowA3shzC:!sr]5DAImg5psegs!#8&F1!u/k4shz0!w$nImgA=gs_infimg!x,g5AUB218Ck6aStmt<ck_tabs_!u/r!y1%s_frame!z5j!#>5'8aci_I_eq!}Lo9in_ranges!#A2v3aci!#=&U3Lib3Mem2wa!zak9s!s-$_ofC!#:X7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewK!#;xB2C=!xybZc8ZcCloseI5Cases;inflate_R!#7Pd2Zc;ZcInfRStmtA@!t%,stmtZA!u4~S!u4nS!u41S!u4~!u4&W!u4nW!u41W!u4'!t-e9!t-$TopA>!t+'zc_ok!t&g:ZcHkStmtIA!v4+zcAK!t$e7Zc!v0$8zc_libDA!#@we!v&$C2MainA@compress2_proof!v+d3D6A=AsanCalleeR6aE!sQ$memset_run6aR_ok!#5+b:AsanLawsAI?fake_flag_AI_of!#7mh:AInstanceF8AHI_free!u'c!#T$$RelA@!u&$release_AH!|Pfd=ZdInitTopZcA2Cde!zG$Init2_zcA_ok!~cu7errci_I!t$u:aci_rseg_I!#NJ;:comparison!#O6-!sL>1!sLH3!#;h76eq_ind!#LM74True!#Oz95False!to4!s_/1!t?89!s_$_ind!#JS;2le!wAu6hfkb!#7{g7ZcDEndA>!zK&End_zc!#6qed<ZdDeflW4TopA?!t,&_hkA1_ofI=!t-q2OP7FPS!#Wv$!#5xf:DeflInstWA!}^'!#5q$gF_AIw!#5sorame_geo!#5sh!#=@$DeflStmtA<DEFL_STACK_!#92g6SmFk6aG!#bx/!v9$PFk_!#;Ci!#=C$A6HKA_ZCK!#Zg;1!}->t!wkc5ZRepA6hka_za!#Ul<powK!#YG:!#4|H2!txof!ssi7hka_hdr!{Pn>!{P%hb!{Ol9ZcU!#A]$Bun!#A_r!#6u$IInitAC!#Dc%Init_!#=B&!#BgpF!#Bg6F!t6f!#84$IEnd!#H#'!#84&!#ZgT2DU!#3g$U2StuckOk9inf_stuc!#D`[!sz%:ZcU2FactsU>car_!#Hu&u2!s~l=ui!s}l8ZcU2TotU>tot!s|l!{7$DtOkU8u2_dt!#HV]!sw%<ZcU2CarInitU;!vv%it2_u!vsl;!vs$!sz$2!#Lho?!~/'!~-m!#36+A!#36+!t,&".
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

#[local] Abbreviation AIz := (@ASpMachI.AI_I rc).
#[local] Abbreviation HPz := (ZcHpA.HPZ AIz).

(** the inflate_fast() contract r2's InflA_LenA6a takes:             's J6AF/IffspecF.inflate_fast_spec6aF_ok
    (           , published         ;      bulk) *)
#[local] Abbreviation IFF := IffspecF.inflate_fast_spec6aF_ok.

(** ** The premise column at AI_I (        A_infwDispI's, at HPZ) *)
Lemma ITF_Z : Callee6iaF.itable_run6aF (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AIz).
Proof.
  exact (Itab6aF.itable_run6aF_ok _ _ (FrameHeapA.aheap_frame_of_AI AIz) SmFk6a.stack_malloc_run6aPFk_2
           FrameRelA.fake_release_AHI AsanCalleeFk6a.asan_memset_run6aFk_ok).
Qed.

Lemma HP_mf_Z : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
  ictxA v -> HPz v RNG M -> InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPz v RNG M'.
Proof.
  exact (ZcHpmfA.HP_mfIZ AIz (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _)).
Qed.

Lemma ITC_Z : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> InflA_G4Sa.itcall_ia v (HPz v RNG) RNG.
Proof. exact (ZcHpmfA.ITCZ AIz ITF_Z (FrameShAI.frame_fixed_AI_of _)). Qed.

Lemma LENH_Z : InflA_LenWa.arm_stmtA_L7 LEN_.
Proof. exact (InflA_LenA6a.len__armA_L7 InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF). Qed.

Lemma AMEMCPY_Z : IbMcF6a.asan_memcpy_run6aM.
Proof. exact AsanCalleeFk6a.asan_memcpy_run6aFk_ok. Qed.

(** ** G4's heap arms at HPZ *)
Lemma arm_TABLE_Z : InflA_G4Sa.arm_stmtA_H TABLE HPz.
Proof. exact (InflA_TabR3a.arm_TABLE_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_LENLENS_Z : InflA_G4Sa.arm_stmtA_H LENLENS HPz.
Proof. exact (InflA_LlR6a.arm_LENLENS_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_CODELENS_Z : InflA_G4Sa.arm_stmtA_H CODELENS HPz.
Proof. exact (InflA_G4Sa.arm_stmtA_H_of_W _ _ (InflA_ClR11a.arm_CODELENS_W HPz HP_mf_Z ITC_Z LENH_Z)). Qed.

(** ** THE DISPATCHER at HPZ: every mode HEAD .. SYNC (    item 1) *)
Lemma armsTH_Z : forall m, HEAD <= m <= SYNC -> InflLoopTH6a.arm_stmtA0TH HPz m.
Proof.
  intros m Hm.
  destruct (Z.eq_dec m HEAD) as [->|N0]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzHdA15.arm_HEAD_simAT)|].
  destruct (Z.eq_dec m FLAGS) as [->|N1]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_FLAGS_simAT)|].
  destruct (Z.eq_dec m TIME) as [->|N2]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_TIME_simAT)|].
  destruct (Z.eq_dec m OS) as [->|N3]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_OS_simAT)|].
  destruct (Z.eq_dec m EXLEN) as [->|N4]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_EXLEN_simAT)|].
  destruct (Z.eq_dec m EXTRA) as [->|N5]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA4.arm_EXTRA_simAT)|].
  destruct (Z.eq_dec m NAME) as [->|N6]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzNamA5.arm_NAME_simAT)|].
  destruct (Z.eq_dec m COMMENT) as [->|N7];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzComA5.arm_COMMENT_simAT)|].
  destruct (Z.eq_dec m HCRC) as [->|N8];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of _ InflGzHcrcA4.arm_HCRC_simA))|].
  destruct (Z.eq_dec m DICTID) as [->|N9];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICTID_simAT))|].
  destruct (Z.eq_dec m DICT) as [->|N10];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICT_simAT))|].
  destruct (Z.eq_dec m TYPE) as [->|N11];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPE_simAT))|].
  destruct (Z.eq_dec m TYPEDO) as [->|N12];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPEDO_simAT))|].
  destruct (Z.eq_dec m STORED) as [->|N13];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m COPY_) as [->|N14];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m COPY) as [->|N15];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
              (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_Z))))|].
  destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_TABLE_Z)|].
  destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_LENLENS_Z)|].
  destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_CODELENS_Z)|].
  destruct (Z.eq_dec m LEN_) as [->|N19];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
              (InflA_LenA6a.len__armA InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF))))|].
  destruct (Z.eq_dec m LEN) as [->|N20];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
              (InflA_LenA6a.len_armA InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok IFF))))|].
  destruct (Z.eq_dec m LENEXT) as [->|N21];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA)))|].
  destruct (Z.eq_dec m DIST) as [->|N22];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA)))|].
  destruct (Z.eq_dec m DISTEXT) as [->|N23];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA)))|].
  destruct (Z.eq_dec m MATCH) as [->|N24];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MtA2a.match_armA)))|].
  destruct (Z.eq_dec m LIT) as [->|N25];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA)))|].
  destruct (Z.eq_dec m CHECK) as [->|N26];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1ChA7.arm_CHECK_simAT))|].
  destruct (Z.eq_dec m LENGTH) as [->|N27];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1LnA2.arm_LENGTH_simAT))|].
  destruct (Z.eq_dec m DONE) as [->|N28];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_DONE_simAT))|].
  destruct (Z.eq_dec m BAD) as [->|N29];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_BAD_simAT))|].
  destruct (Z.eq_dec m MEM) as [->|N30];
    [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MemA.mem_armA)))|].
  destruct (Z.eq_dec m SYNC) as [->|N31]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflLoopT6a.arm_syncAT)|].
  exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
    COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
    in *.
  lia.
Qed.

(** ** The loop at HPZ (    item 2) *)
Theorem loopTH_Z : InflLoopTH6a.loop_stmtATH HPz.
Proof. exact (InflLoopTH6a.inf_loop_simATH HPz armsTH_Z). Qed.
End FXG.

(** ** PART 2: inflate()'s three cases at THE instance (    items 3-5) *)
Section Cases.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AIz := (@ASpMachI.AI_I rc).
  (** HFKB at the instance (        D17b/DUA/Sp/ZcLibI.hfkb_I, ported): a live fake frame is 64-aligned and a multiple of
      64 long; AFAKE (the fourth conjunct of the instance's AHEAP) gives it as fk_frame L c pos, its size fk_fsize c *)
  Lemma hfkb_I : forall L RNG st LB (m : word -> option byte) c F n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AIz L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.
  Proof.
    intros L RNG st LB m c F n H HIN. unfold ASpMachI.AI_I in H.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_E in H.
    destruct H as (_ & _ & _ & HFK).
    assert (FK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.AFAKE L LB m) by exact HFK.
    destruct FK as ((G0 & _) & _ & _ & _ & _ & _ & _ & _ & FB).
    destruct (FB c F n HIN) as ((C0 & _) & EN & pos & _ & EF & _).
    split.
    - rewrite EF. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame_al64 L c pos G0 C0).
    - rewrite EN. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize.
      rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

  (** errno's client row at the instance (ZcHookA.zc_ci_errnoA), from ASpMachI.img_factsI *)
  Lemma errci_I : ZcHookA.zc_ci_errnoA AIz.
  Proof. pose proof ASpMachI.img_factsI as IFI. destruct IFI. unfold ZcHookA.zc_ci_errnoA. eassumption. Qed.

  (** inflate()'s static tables in a client row of the instance (ZcUwGDBA's ACI_INF): the R segment's row of r2's
      drv_img_ranges, img_lo .. seg1_lo + 0x1000 (the row ASpMachTac's discJ names for the image's read-only words) *)
  Lemma aci_inf_I : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AIz)
                               /\ fst iv <= InflCtx6a.IA_ORDER /\ InflCtx6a.IA_DISTFIX + 128 <= snd iv.
  Proof.
    exists (AddrA.img_lo, AddrA.seg1_lo + 0x1000). split.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In].
      repeat (first [left; reflexivity | right]).
    - cbn [fst snd]. split; vm_compute; congruence.
  Qed.

  (* one discharger per case premise (placed instance lemmas;          's        zl1-zl4 over     ) *)
  Local Ltac zcJ :=
    first [ assumption
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi.A_infwMsgA.msgv_okA
          | exact SmOcc6a.stack_malloc_occ6a_0
          | exact AsanCalleeR6a.asan_memcpy_run6aR_ok
          | exact FrameRelA.fake_release_AHI
          | exact (AsanLawsAI.fake_flag_AI_of _)
          | exact (AsanLawsAI.frame_hb_AI_of _)
          | exact (AsanLawsAI.frame_geo_AI_of _)
          | exact (FrameShAI.frame_sh_AI_of AInstanceF.AHI_free)
          | exact (FrameShAI.frame_blk_AI_of AInstanceF.AHI_free)
          | exact A_updwinF.auwA_enterW_ok
          | exact A_uwFromWinF.auwA_from_win_ok
          | exact InflCallC.padc_proof
          | exact InfcLoop.dispatch_okc
          | exact InfcCall.entryc
          | exact errci_I
          | (intros ?; exact Ck6aProofF.crc32_run6aF_ok)
          | (intros fx'; exact (@Ck6aNcF.adler32_run6aF_nc_ok fx'))
          | (intros fx'; exact (@loopTH_Z fx' rc))
          | solve [ eapply ZcUwGDBA.uwc_okZA; first [ exact aci_inf_I | exact hfkb_I | assumption ] ] ].

  Theorem inflate_R_I : ZcInfRStmtA.inflate_R_stmtZA AIz RESV.
  Proof. apply ZcInfRtopFA.inflate_R_okZF; zcJ. Qed.

  Theorem inflate_S_I : ZcInfSStmtA.inflate_S_stmtZA AIz RESV.
  Proof. apply ZcInfStopFA.inflate_S_okZF; zcJ. Qed.

  Theorem inflate_W_I : ZcInfWStmtA.inflate_W_stmtZA AIz RESV.
  Proof. apply ZcInfWJFA.inflate_W_ZA; zcJ. Qed.

  (** ** PART 3: ZCL at THE instance under ruling (A) (    item 6;                    INF_IMG := glob_shzTopA) *)
  (** the R segment's client row img_lo .. seg1_lo + 0x1000 covers [lo, hi) *)
  Lemma aci_rseg_I : forall lo hi, AddrA.img_lo <= lo -> hi <= AddrA.seg1_lo + 0x1000 ->
    exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AIz)
               /\ fst iv <= lo /\ hi <= snd iv.
  Proof.
    intros lo hi Hlo Hhi. exists (AddrA.img_lo, AddrA.seg1_lo + 0x1000). split.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In].
      repeat (first [left; reflexivity | right]).
    - cbn [fst snd]. split; assumption.
  Qed.

  (* goal-shape dispatch first: vm_compute ONLY on the small numeric / row goals (a vm_compute tried on a hook
     contract's statement does not end: round zc7) *)
  Local Ltac zclLeaf :=
    lazymatch goal with
    | |- 0 < _ < _ => split; vm_compute; reflexivity
    | |- 0 <= _ => vm_compute; congruence
    | |- exists iv, In iv _ /\ fst iv <= RTlsA.RERRNO_A /\ _ <= snd iv => exact errci_I
    | |- exists iv, In iv _ /\ fst iv <= _ /\ _ <= snd iv => apply aci_rseg_I; vm_compute; congruence
    | |- forall fx, DeflApiF6a.deflate_run6agF _ _ _ _ =>
        let fx' := fresh "fx" in intros fx';
        apply (@DeflInstWA.deflate_run6agF_AIw fx' rc AIz (AsanLawsAI.frame_geo_AI_of _)); vm_compute; congruence
    | |- _ => zclLeafX
    end
  with zclLeafX :=
    first [ assumption
          | exact AsanCalleeR6a.asan_memset_run6aR_ok
          | exact AsanCalleeF6a.asan_memset_run6aF_ok
          | exact (AsanLawsAI.fake_flag_AI_of _)
          | exact (AsanLawsAI.frame_hb_AI_of _)
          | exact (AsanLawsAI.frame_geo_AI_of _)
          | exact FrameRelA.fake_release_AHI
          | exact AsanLawsAI.heapfkI
          | exact SmOcc6a.stack_malloc_occ6a_0
          | exact AsanCalleeR6a.asan_memcpy_run6aR_ok
          | (intros ?; exact SmFk6a.stack_malloc_run6aPFk_1)
          | exact SmFk6a.stack_malloc_run6aPFk_1
          | exact ZcU2StuckOk.inf_stuck | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
          | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2DtOkU.u2_dt_ok | exact ZcU2CarInitU.car_init2_u
          | exact ZcU2FactsU.ui_init2_u2
          | exact errci_I
          | exact hfkb_I ].

  Theorem ZCL_I : ZcStmtA.zc_libDA AIz RESV GlobShzTopA.glob_shzTopA.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZcCloseI ()) [] "##KBp%1p%2p'2g0000p,2rcO1g001Q!s2$g0032S10!s3'4LS11!sL&O2g005]S12g006;S13g006`S14O1O1S15O3S16eQ16g007E!t&,8\S17g00:2S18g00;:S19g00<DS1:g00<dS1;!sP$>9S1<g00>\S1=Q13!s%4!t9&>O1S1?O1!s4%@O1!sd$?:Q1<Q1=Q!sA%S1AO1S1BpB1000S1CQ!uN&Q!uI+f4f3f2f1f0O7S1Dg00?\S1Eg00@7g00AHS1Ff5!t'$B\S1GO2S1Hg00D5S1Ig00DOS1Jg00DmQ!sO%Q12!tL%2g00EMS1KO3S1LO2!tS%i201mpB1120i212LB!s2$1i222st!s2$2i233RNG!s3$3i241L!s1$4g00Ek!u,&Q17Q18Q19Q1:Q1;O1Q1CQ1DQ1EQ1H!s+$Lg00GB!ud&!u9'HSS1M!tw+GO2O3O2!ti'!td%!t^%!tX%!tQ%!tL+I0Q1Cg00JLS1Nf0O1Q!vG$KhS1Og00M4S1Pf!uw%!w{0g00N<S1Q!s7'Q!sC-Q!s+'!x?$RO1S1SO1S1T!x-%U!s,%V!xW%!s$/!t5'Q!s%-4!sG/S1WO4!v%$OQ!tf9!tR-VO1S1X!t25!si%g00NaS1Y!sn<!tM%!sf62Q1@O1S1ZO4Q!sf>!v3/QQ!ul'[!sv3O1Q1ZO4O2!w{3g00On!xq$!w^'Q!t|A!s+%!t/8!sV5!u8$\!sH'S1]O1!vx&!t2F!s5+QQ!xC%!s$9!sj$\!t#+O!w1B!s%/!s>%S!t&=!yC0R!s:&4g00QKf1O1!vm8Rg!#3/1g00TC!#5^&3!w2$!w5$!t+$Jg00UXg00Vn!s]2O2f0O2!uJ$IQ1Bf3g00XFS1^g00YDS1_!tP$1S1`O1f4Q1`O1O3g00ZVS1a!sZ%g00ZoS1bQ1P!sH%3g00[lQ!#53$cO3O1Q!sR'Q!sM+^Q1_f2!ua$3Q!sL%!uY%!#48+51a!uf$5Q1Nf2!sF'!sD'62m'!sE$6!v3+\Ng00]l!uY2p,4RESV!te$_Lg00`j!sH>bJg00ch!sH>eH!sC9!#7M%6g00fd!sf>h>!sC9Q1Ng00iT!t+:9g00k2S1dg00lZ!sC$g00n5S1e!x:+S1fg00oOS1!y5%O1g010!ue:g012OS1hg013i!{17]O1S1i!zN%S1j!s,%kQ1M!#4Y<!{s;!s2%4O1!s$E!t'$i!uD%lQ1Ig015FS1mg015lS1ng016RS1oO3S1pf0Q1pg0178Q1mQ1n!s+$mp-0f0g017Tg0180S1qQ1qi271cn0112700030!s#$i281epB0128g018MQ1of0O6Q1qg018iQ1qf0O2i291HpB2129i2:3Heq!s3$:i2;1x!sd$;S1rg019HS1sQ1kQ1kO2dQ1rQ1sQ1lQ1lO2dO4g019dS1tO6S1ug01;=!xx;hO4S1vg01<W!sI2g01>7S1wg01?Tf0!sD5A7!s:&!y,,g01BRS1x!t_'2Q1jO1Q1xO2dO6i2<3fx0!u>$<Q!t$$Cn!t$&O2i2=2f!u[%=Q!ym/EQS1yg01FeS1zg01G@S1{Q1Kg01G\S1|Q1y!x3%}Q1{Q!s6&g01HiQ15Q1ZO2S1~O2S20g01IFQ!xP$I`O2S21Q1}dQ21Q20dO4Q1zQ!t$'JFS22!t$'23Q1{Q!s6&Q!ss%4!s]$3!sd%4!sd$!uj%Kg01KS!sa&dO9S25g01La!vK4S26f7O<g01N;!we9f9Q1dQ1f!v,0O[!sS9g01Q;Q1hO5S27!zT$Rc!sP9!xd%!zG$T=S29g01ULS2:g01VdS2;g01X;S2<g01YQS2=g01ZbS2>g01\9S2?Q1Nf5f6f4f7Q1tOGg01]N!u8KQ1uQ1vQ25Q!uu+^k!scL27f0Q28Q29Q2:Q2;Q2<Q2=Q2>Q!te5O8i2>3INF!|R$>i2?2CW!s2$?i2@2CS!s2$@i2A2CR!s2$Ai2B9IMG_FRAME!s9$Bi2C!s9%ACT!sX%Ci2D!s9$TREE!s9%Di2E6HFAKE3!s6$Ei2F!s6%2!s6$Fi2G4HSM!s4%Go").
Qed.
End Cases.
