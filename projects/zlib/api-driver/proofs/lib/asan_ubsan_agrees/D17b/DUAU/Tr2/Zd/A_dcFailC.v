(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 23 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                    (ASan text md5         , first 8), made by                           with the rules                                 A COMPOSITION, no machine step of its own. What differs from the ASan text, all read off the LAID                      (      's adcA_fail, adcA_fH, adcA_fP, adcA_fW, adcA_fS, adcA_fret): (1) the register file between the failure pieces (dc_jms, mid_pieceC, dc_ostepC, dc_owalkC, fail_tailC's TAIL): s4 .. s11 = the shadow of NS + 96, NS + 5888, NS + 112, the shadow of pv + 80, NS + 16, the shadow of pv + 72, NS + 96, the shadow of NS + 112 (the ASan text: the shadow of pv + 80, NS + 112, the shadow of pv + 72, the shadow of NS + 112, NS + 96, the shadow of NS + 16, NS + 120, NS + 16); fail_tailC's entry file is the both adcA_fail's (s8 = pv + 64 there); (2) the frame has ELEVEN cells and no junk list: mid_pieceC, dc_ostepC and dc_owalkC take v0 v8 v16 v24 v32 v40 v48 v72 v80 and fix the slots 56 / 64 to the shadow of NS + 120 and NS + 120 (the both adcA_fH reads head through them; the ASan text: junk j0, ten words, the slots 72 / 88 fixed); fail_tailC's frame premise, TAIL's and BF6 are the eleven cells of the both adcA_fail; fail_tailC keeps its list j0, now unused, so that its arity is the template's (its citer A_dcAfterBC passes one list to it and to ok_tailC); (3) the both adcA_fail's two exits: the zfree entry has a2 = zfree and a3 = the shadow of NS + 16 (the ASan text: other a-registers), the NULL exit has a0 = dest, a1 = 0 and a3 = the shadow of NS + 16; (4) numbers: the frame 192 (the ASan text: 208), the image range         ; (5) the Requires and whole paths point at the Both texts (          ,                 , DU and the image-free DslSpec texts stay). It stands on EDITION 2 of                      and on                    , ZdInitEndA1, ZdInitEndA2. Other comments are the ASan text's. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): THE FAILURE TAIL. At pending_buf's zalloc return with some
   array denied: A_copyCS.copy_postA's None branch.             's ZdInitFailA1.fail_tailA shape.
   zlib 1.4 (                 , rewritten on the 1.4 walks): 1.3.1 called deflateEnd(dest) here, and this text ran
   deflateEnd's whole lift (ZdInitEndA2.dend_owalkA). 1.4 frees pending_buf, head, prev, window (each when not NULL)
   and the copy through the SOURCE's zfree, five calls of deflateCopy's own, then writes dest->state := NULL:
   - [dc_ofreeC]: one optional free: at the zfree hook (ZdEndA1W.ade_hfreeA, generic in the registers) when the
     slot holds a block, straight on when it is NULL;
   - [mid_pieceC]: the shape the three middle pieces share (A_dcStmt.adcA_fH / fP / fW, with their S := NS: the
     pieces read the source's struct nowhere); [dc_ostepC]: one middle piece and its optional free;
   - [dc_owalkC]: from the pending_buf slot to the state's zfree return, the replay of the model's frees done
     (ZdInitEndA2's removal lists, as dend_owalkA);
   - [fail_tailC]: A_dcStmt.adcA_fail, the walk, A_dcStmt.adcA_fret, the post.
   The source is read only through its z_stream's two hook words, kept by the frees (its block is listed). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA1W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdHeapKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcRun14A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdInitEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdInitEndA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_dcFailC () := KReplay.lz_vm "##s0I<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr25AsanW5ABase7alayout00C9!t'[LibA5ExecF9footprintI!st\Spec8AsanCtrl6astate00I47Corelib4Init9Datatypes4list!sF?prod!uT_!t^04aptr!t:,7Numbers7BinNums1Z00!wkv6ablock00I45stdpp9bitvector;definitions2bv00K!tk=N02!sD=8positive!sKI3!w7<6option00C!v#i2Zd8A_dcStmt8adcA_geo!t&v9!t&$sgeo!{pg3rng!wQ>Z02C56Stdlib6ZArith6BinInt1Z3sub!wIG1C!z$wl_top!t$p7AFpZone3fpk!t#p=AMalloc_iface5AHEAPC!zU;3app!sC,5Lists7ListDef3mapC;!thh8ArmStmtA9to_!}m%!xW<2le!xs=add!zF\3Lib8RunConst4ATOP!|>rMidC:DC_STACK_CC4!u<&!vu%4List2In!vqs8ab3_addr!t#xsize!#5'15Logic2eq!#4{k!zw7:aheap_pres!t4~3aci!ygi7ATOP_lo!stohi!wA83and!wBl3D6A8Callee6a6AM_STK!}6<6modulo!#7i?1!}t=pow!zcj7LayoutA:HIGHMEM_LO!#3W=t!tDr8amem_rng!|$9or!#=}w7adcA_fp!#?${sf!#8>j7ShadowA4shz0C:!szd6DAUImg5psegsI!|p_5Cells4cell!#F}]3Lib4Step8rw_cells!|A=of_natC!u'e:!t7$_size!ytwDC_SIZE!t%m7ZdEndA5;In_LO_heapA!t+u<In_LBL!t,s!#=g+blk_rangeCK!#N+@1I!#>/&9micromega:ZM!s1';!y/%!td$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#PR<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#A]:1!va=bool!#QT-!sF81!tZA=!tZ0C!yQ<4find!#>tm9!#>t$F6a<win_shad_rng!#?~v8!sS$win!#:>q9s!s-$_of!#@C<div!~WB2K!~WM2!{#D5Psatz06!sOK4!|D>3Pol01!#C5?3!t6K2!u|<3nat!sEC1!vBN1!#5s?3!sD@2!#5sE8!#3nD2!#3nH!#4`E3!v6<!#[Y&!t:J3K!#J&;1!#W@w7rng_!#WDr!t'':zapart_img!vbE4!tQp!#fa%AIMG_HI!#]mf!vH$sub!sr\6Common7RunDraw:atop!#?[%!wCw9!wC&hm!#Bns2B!#G8&_pres_stkA!#6Z24Znat5Nat2Z9is_nonneg!}nF5!sJF3!uH~!uH%blkA!zNwab_addr!#9b<prod!#cew7ab!#Jt$!v}59SatDivModCZ_mod!ws&!s,&!#;{;>pow_po!xJ'!#S,74True00!sj<:pow!y2M6!#3LD7".
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

(** the machine between the failure path's pieces: the frame's sp, s0 = the copy NS, s1 = the shadow base, the
    s-registers as A_dcStmt.adcA_fail leaves them *)
Definition dc_jms (pc sp pv NS : Z) (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 192)) y3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y10 y11 y12 y13 y14 y15 y16 y17
          (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
          (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112)))
          y28 y29 y30 y31)
     FR (wz pc) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).

Section FailTail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).
  #[local] Abbreviation replay := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  (* ===================================================================== *)
  (** ** one optional free *)

  (** a slot's pointer is a word; a slot with a block is not NULL *)
  Lemma oval_factsC : forall (Lay : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) stm (LO LBL : list ablk3) (FK : list ablock) (m : mem)
      (bl : list (N * (aptrA * Z))) (o : option (N * ablk3)),
    AHEAPa Lay RNG stm (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot bl LBL o ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o < 2^64 /\ (o <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o <> 0).
  Proof.
    intros Lay RNG stm LO LBL FK m bl [[i k]|] HA OS; cbn [oval oslot] in *;
      [| split; [lia| intros X; exfalso; apply X; reflexivity]].
    pose proof (LibRepAP.bmapA_In _ _ _ _ OS) as IN.
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ k HA (ZdEndA5.In_LBL_heapA LO LBL FK k IN)) as (BK & BN & BT & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX in AHI. unfold HOOK_HDR_A.
    split; [destruct BK as [[B1 _]|[B1 _]]; lia| intros _; destruct BK as [[B1 _]|[B1 _]]; lia].
  Qed.

  Lemma dc_ofreeC : forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3)
      (FK : list ablock) (m1 m : mem) (sp lo NS RA : Z) (o : option (N * ablk3)) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
      (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
    fpk Lay RNGs RNG ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL o ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) ->
    In [AFREE_PC; RA] (al_U Lay) -> 4096 <= RA < 2^63 -> RA mod 2 = 0 -> RA <> AFREE_PC ->
    0 <= NS <= sp - 192 ->
    apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
    (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m' : mem)
            (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk Lay RNGs RNG' ->
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m1 m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) z10 z11 z12 z13 z14 z15 z16 z17
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (wz RA) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz RA) (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) a0 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o)) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) z10 z11 z12 z13 z14 z15 z16 z17
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (wz RA) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))).
  Proof.
    intros Lay RNGs RNG d st LO LBL FK m1 m sp lo NS RA o rest gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc Q
      LE HA LR OS MI ST LOA LOS SP16 STOP FSTK U2 RAR RA2 RAN NSR KP K.
    unfold A_dcMidC.DC_STACK_C in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (oval_factsC Lay RNG _ LO LBL FK m _ o HA OS) as [OVR OVN].
    destruct o as [[i k]|]; cbn [oids oval oslot map app] in *.
    - split; [| intros Z0; exfalso; apply OVN; [discriminate| exact Z0]].
      intros _ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      eapply (ZdEndA1W.ade_hfreeA AI RESV Lay RNG d st LO LBL FK m);
        [exact HA| exact LR| exact OS| exact MI| exact ST| exact LOA
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | lia
        | rewrite unsigned_lit by lia; exact U2
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; exact RAN
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|];
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
        | ].
      intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE' HA' SOE MI' ST' KP'.
      rewrite ret_pc_even by lia.
      pose proof (K RNG' st' m' (wz RA) t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE LE')) as K1.
      rewrite lremsA_one, bremsA_one in K1.
      exact (K1 HA' SOE MI' ST' (ZdEndA5.apres_stepA AI LO i (d_blocks d) LBL FK (sp - 192) m1 m m' KP KP')).
    - split; [intros NZ; exfalso; apply NZ; reflexivity|].
      intros _ r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31.
      pose proof (K RNG st m r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE HA eq_refl MI ST KP) as K1.
      cbn [bremsA lremsA] in K1. rewrite A_hookF.sd_blocks_idA in K1. exact K1.
  Qed.

  (* ===================================================================== *)
  (** ** the facts a failure-path piece asks, at a memory after some frees *)

  Lemma dc_factsC : forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) stm (LO LBL : list ablk3) (FK : list ablock)
      (m1 m : mem) (sp lo pv pd NS : Z) (bz kv kS : ablk3),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) -> fpk Lay RNGs RNG ->
    AHEAPa Lay RNG stm (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
    In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    In kS LBL -> NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG sp pv pd /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG NS NS
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS 5968
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> sp - 192 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= 2^47 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs)
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> pv <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= pv + 112 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs)
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> NS <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= NS + 5968 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs).
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_dcFailC ()) [] "#,C_p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001MS10Q10g002[g003kS11g004KS12Q12g004kS13g0067S14O2S15Q!s-%6O1S17Q17Q!sY$6US18O1g0081S19g008TS1:g0092S1;Q!s%1g009WS1<O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1B!sw$:<Q19Q1:Q1>O1O1O1pB1000S1CQ1CQ14!s%16!s%%g00:^S1Df7f6f5f4O4g00<:S1Ef8!s:+5g00=WS1FfAg00>_S1GQ!tz4!s%1A!tQ%!s$%S1HO1S1IO1S1J!s9'Kg00?=S1LQ!stE;!v&%?ZS1MQ1M!s7$MQ!s2,;!s8'!vH&N!s,%O!tS/!s$=S1PQ1KO2S1QO3Q1FfBf9Q1Lg00@?S1RfCO1f9O2O3g00AYp,2rcfDfCfB!vK$C2!s8$p,2AIfEfCfBg00DSS1SQ18g00E0S1T!w3$!s4$LS1UQ1SQ16fAf@O3O4f?O3f=O7g00FfS1Vg00GBS1Wg00G_S1X!t,$O1!vE$!vf$YO2f<O2Q1VQ1Wf=g00HjO2f>!s9$f?Q1RfHO1O2g00JHS1ZQ16f;fEO3Q!t'$J_S1[f<O1!sX&Q1Wf?!wK4M!vn/\O1S1]!vN,^O2Q1WQ1[f=!z9$L8S1_f=O1O2O2Q!t@%=fH!t@$Q1[f>O1fB!t;+CQ!sg-?O1Q1_f?!sb0?fJ!w4$MQS1`Q14fC!sT&@!u~&!{b$aO2!t0&W!sE&AO1Q1aO2!uD7;!yO7!uV&bO1S1cO1S1d!y,/e!s1,f!u#+!t2$_fA!u#%g00Mk!wh$g00OQ!xy,O2!xT$8Q!xk'Q!xf+NfM!xf$LO3Q1LfI!t|1!zs+S1gO2fKfJO6g00Q0!xv+V!|@J!s%FM!s%:!sA>!s%/\O1!s$9S1h!sA;!s$MS1iQ!{e+O2S1jg00R>!u~/!|'0;!s%g!ud>hO1S1k!u-E!s$B2S1lfDQ1DfLfKfJfIO4g00SLS1m!{3+fLQ1g!yt$SgS1nO2fMO2Q1mQ!{u$g00UBS1ofM!un$?O1S1p!sT$UbS1qO3!sP$VfMg00V@S1r!v='!{U&s!s6$MQ1dO1S1tO1S1uO2S1v!t2&Vg00V]S1wQ1LQ1LfM!t[$Q1n!}Y%mg00X7S1xQ1qfK!tf-Q1ofK!t&$>O1S1yO2Q!t\&g00XSS1zfK!~Z&mg00YkS1{!~r&!s>%S1|fLO2!u2$fK!t<&!sH$P!t7+!tD$J!tD2JQ!t</Q1zfJ!t7'Q!t2+!s9%S1}!t2,J!t21J!sX0}!tB%VQ1|!sO'!sL$LO2!s$?!uS%ZES1~fUfNfLfKO4!s;%[`S20fUfJfJ!v5']<S21g00^PS22fOfLQ1^!sU$Q21Q!s8$JQ1f!s8%14!#?'$_`S23O1g00`jS24Q22fRf1f0O4S25!ts$LfQ!wz$S26f!u/'Wf3g00b5S27g00bUS28f2!zP&29Q1vO2S2:Q!sv%Tf4f3O4S2;!#?+$!s+/i202cspB1120i211A!s1$1!tp+Q23O1Q!tX$fO!tM'29Q1WfP!wI$O2Q!s~7!sx%!ss'!sp3M!sp1NQ1f!spH!wa/f0!|p,N!{;,fO!ye2PQ1p!ye/VfPQ!|+,Q!|#+P!|#2!z\&NO2S2<!sx0N!z_,S2=!zb&N!zO%2>!ze0!s<'?fOO2S2@!tM$fNO!zh0!t1$A!tA,M!u82M!{w4M!{w5!s9%S2B!uw%VfPfM!t51M!sX/2BfN!wI&?!sO'!sL$!tv$CO!{zA!tj,Q!v|4Q!v|526!vu4!wl3O!uZ4O!uZ5!s9%S2DfP!uZ%QfO!s}'2C!s+$!wp$!w[%!wQ/2?!sY,!wD+!w:&{Q!w^$Q2D!sA'!v#$PO!uzC~fYfRfPfO!~B&0fYfNfN!u8%!~P%S!|4%!~b-S!{T%!~b,!{~&!}`$V!~X'E!tS$LfU!~X&F!|?$!~0+X!~0'G!}0C!t31EQ1VfS!}31T!}}+G!}}N!sp$Q!sp1R!}}+G!}}Q!xs'S!yc4T!}a8T!}a9RO2S2HQ!ym/R!}a/I!sA$zfR!y]&JQ!ys/!s<'KfSO2S2L!tM$fRO!|R0!t1$M!tA,QO!{u4!{,2Q!{,5!s9%S2NfS!zR%TfQ!t51Q!sX/2NfR!w,&K!sO'!sL$!tv$OO!zcAVfU!}G6F!v[4S!u@2S!u@4S!u@5!s9%S2PfT!u@%UfS!s}'2O!s+$!wV$!wA%!w7/2K!sY,!w&+!vx&{Q!wD$Q2P!sA'!ue$T!u`B~f]fVfTfS!}E+]fRfR!}E/!{T&!}E-!zt&!}E9Z!}E'Q!}E&Y!}E&R!}E1\!}E'S!}EQQQ1VfW!|S1X!}E+S!}EN!sp$U!sp1V!}E+S!}EQVfW!},8X!},9VO2S2TQ!yS/V!},/U!sA$zfV!yC&VQ!yY/!s<'WfWO2S2XQ1VfXfVO!{v0!t1$Y!tA,U!zk2U!zk4U!zk5!s9%S2ZfW!z8%XfU!t51U!sX/2ZfV!vm&W!sO'!sL$!tv$[O!zI?!|v+R!vL4W!u12W!u14W!u15!s9%S2\fX!u1%YfW!s}'2[!s+$!wG$!w2%!w$/2W!sY,!vs+!vi&{Q!w5$Q2\!sA'!uV$X!uQ@~fafZfXfW!|t+afVfV!|t/[!{'%!|t-[!zK%!|t9^!|t']!|t&]!y~$!|q1`!|q'^!|qQ]Q1Vf[!|#1\!|q+^!|qN!sp$Y!sp1Z!|q+^!|qR!|d,[!|d9ZO2S2_Q!yA/Z!|d/`!sA$zfZ!y1&aQ!yG/!s<'bf[O2S2cQ1Vf\fZO!{U0!t1$d!tA,Y!zY2Y!zY4Y!zY5!s9%S2ef[!y~%\fY!t51Y!sX/2efZ!v`&b!sO'!sL$!tv$fO!z7=!tq$[!tq2[!tq4[!tq5!s9%S2gf\!tq%]f[!s}'2f!s+$!w/$!vr%!vh/2b!sY,!v[+!vQ&{Q!vu$Q2g!sA'!u>$\!u9>~fef^f\f[!|J+efZfZ!|J/_!z\%!|J-_!y|%!|J9b!|J'h!|J&a!|J6d!|J'i!|JQhQ1Vf_!{X1`!|J+i!|JN!sp$]!sp1^!|J+i!|JQ!xw$]O2S2j!xz0^!|,/k!x}&^!xj&l!y$0!s<'mf_O2S2nQ1Vf`f^O!zv0!sH$o!wO$!t71]!z34]!z35!s9%S2pf_!yX%`f]!t-1]!sX/2pf^!v<&m!sO'!sL$!to$qO!yi;!tb'_!tb4_!tb5!s9%S2rf`!tb%af_!sp'2q!sQ$!v{$!s^&!vc%!vY/2m!s`,!vL+!vB%1{Q!vf$Q2r!sA'!u6$`!u1<~fifbf`f_!{t+if^f^!{t/c!z-%!{t-c!yN%!{t9f!{t's!{t&e!{t6h!{t't!{tQsQ1Vfc!{&1d!{t+t!{tN!sp$a!sp1b!{t+t!{tQ!xo'a!{d/u!xr&b!x_&v!xu0!s<'wfcO2S2xQ1VfdfbO!z\0bO2S2y!y&,a!x[&!t%'a!yu5!s9%S2zfc!y;%dfa!s{1a!sX/2zfb!uy&w!sO'!sL$!td${O!yL9zfc!tH5!s9%S2|fd!tH%efc!sX'2{!u;,bO!|D1b!|D1!vF/2w!sr,!v9+!v/&{Q!vS$Q2|!sA'!u-$d!u%:~fmfffdfc!{O+mfbfb!{O/g!ya%!{O-g!y%%!{O9j!{O'}!{O&i!{O6l!{O'~!{OQ}Q1Vfg!z]1h!{O+~!{ON!sp$e!sp1f!{O+~!{OQzfe!xT%30!xj0f!s<&1fgO2S3!wy$hffO!z70fO2S33!xw,e!xw2e!xw1!t12!tG'4fg!y%%hfe!t-1e!zO/34ff!ui%31!sO'!sL$!to$5O!y:7!t9'g!t9&6fh!t9%ifg!sK'35!u7,f!u72f!#8N3f!|5231!sy,!v<+!v2&{Q!vV$Q36!sA'!t~$h!ty8~fqfjfhfg!{5+qffff!{5/k!yG%!{5-k!xg%!{59n!{5&37!{5&m!{56p!{5&38!{5P!sz$fk!zC1l!{5'!ssE!sp3i!sp1j!{5'!spCO!{52!x_'i!x_&9fjO2S3:!t|%iO!yu0!sA$;!xl,i!xl2i!xl4i!xl39fk!xl%l!t'3!ss'{Q!tL$!uL&!tc$<!sR'!sO$kO2S3=!y$53=!th,j!th2j!th4j!th3<fl!th%mfj!sy+;!sG0!u1%Q1Wfk!sd$!sO'!te$lO!zb7ufnflfk!zb+ufjfj!zb/o!xt%!zb-!t|$!zb;r!zb'>!zb&q!zb6t!zb'?!zbQ>Q1Vfo!yp1p!zb+?!zbN!sp$m!sp1n!zb+?!zbQ!v}$mO2S3@!xP,m!xP2m!xP4mQ!#=73!s9%S3Afo!xZ%pfm!xZ+@!xZ-Afn!xZ+n!s[&B!sR'!t^$o!x]6!tg$n!tg2n!tg4n!z93Bfp!t]%!sd$O!{{-n!sN2o!td+o!z@%n!ta-p!t_4~fyfrfpfo!z>+yfnfn!z>/s!xP%!z>-s!wp%!z>9v!z>'C!z>&u!z>6x!z>'D!z>QCQ1Vfs!yL1t!z>+D!z>N!sp$q!sp1r!z>+D!z>Q!xE$p!xE2q!xE4q!z-5!s9%S3Efs!xO%tfq!xO1q!xO0Efr!xO+r!sb&F!sY'!sV$s!xR4!t_'r!t_4r!y~3Fft!tU%ufr!tU1r!sN2s!tU+s!y~%r!tR-t!tP2~f}fvftfs!y|+}frfr!y|/w!x6%!y|-w!wV%!y|9z!y|'G!y|&y!y|6|!y|'H!y|QGQ1Vfw!y21x!y|+H!y|N!sp$u!sp1v!y|+H!y|Q!x6't!x64u!yo5!s9%S3Ifw!x@%xfu!x@1u!x@0Ifv!x@+v!sb&J!sY'!sV$w!xC2z!sN&!sk-Jfx!t;%yfv!t;1v!sN2w!t;+w!yU%v!t8-x!t60~p+01Bfzfxfw!yV'!s9%vfv!yY/{!wk%!yY-{!w3%!yY9~!yY'K!yY&}!yY5p+01A!y\'L!y\QKQ1Vf{!xj1|!vx&MO2Q!svE!ss3y!ss1z!y_+L!y_Qz!{4&!yG0y!ti&Nf{!x2%|fy!x21y!x20Nfz!x2+z!sb&O!sY'!sV${!x50!s\%Of|!t+%}fz!t+1z!sN2{!t++{!y8%z!t%-|!y63Ff~f|f{!y6/Ffzfz!y6-p+01@!wH%4!s;2z!y<<p+01C!y?'P!y?%!z;$!yB9E!yB'Q!yBQPQ1V!tY%!xP/!z<$!#3~'Q!yENP!w%%!yE0~!yE+Q!yEQ!wX%Mf~!st$!ve&!x'1}O!yc1}!wy%~!x2+~!y8&Rf}!x5,!sq$!x8-!sq$~!xv0R!sJ&!sm%!s3$!t%+!sm/AO2S3S!y$/J!x%$!sB$!sj%!y1-Jf~f~!y12D!w4+!y41D!vW%!y4<G!y4'T!y4,F!y49I!y4'U!y4QT!w=&D!y44E!vu&VO2Q!s|E!sy6B!sy4C!y=+U!y=P3S!xp/!t&$!tk$!sz$!x//!$M`$S3!sJ%!x51D!xz+!xm%W!s;&!sd,D!s{/!sa/E!xk/Np+01G!s=$!sh%!xk-!sB$!y/$C!xq2Hp!vq'4!s>5C!xt@K!xt'X!xt,J!xt9M!xt'Y!xtQX!wy&H!wy4I!vp&ZO2Q!s|E!sy6F!sy4G!xt+Y!xtP!w~&!s|%!w~/F!w~+E!w~1H!s<%AQ!wq%!}m$I!w<+!x2$FO!#\?+!s;$!xY&!#AG%!t~&!#AJ0!s;$g00ccS3[!yj/!uV'3[O2S3\!tB$O!#5/&K!t,&O!#4?+!t?/!uS%Z!s9+VQ!sg%I!sX%!t--H!ue+!sO0H!vM/!zo/Sp+0!yL&!sw%!zo-!sB$!v+$H!zo2M!sW$!zo5M!tQ&!zo>P!zo']!zo,O!zo9R!zo'!$$aP!t$$!t\$!yt4N!#:s'!$$gM!sv+K!sv4L!zl+!$$mQ!yh'I!yh5J!yh7JQ!yc7!s<%S3_!ud$!yc+N!sB$!yc4J!sg5L!}w&`!sF+VQ!st%L!yp4K!yp+!sO0K!yp6!uD-K!uD7K!uD8!s<%S3a!u:$!uD+O!t4+!uD0K!sg5M!tp+!$QA%!sq%M!uA-!u`%!sE0LO!|#8!sx$!t8$!vm$M!|#/!vZ%!sc%!|#1Qp!y|'4!s>5L!|#@T!|#'b!|#,S!|#9V!|#'c!|#Qb!vq&Q!{/4R!|#+c!|#N!sv'O!sv4P!|#+c!|#Q!yQ-M!yQ7N!yQ8!s<%S3d!uT$!yQ+R!sB$!yQ4N!sg5!$Sq$S3e!sF+VQ!st%PO!{o3O!y}+!sO0O!y^4!u#$O!u#8!s<%S3f!tu$!u#+S!so+!u#0O!sg5Q!tS+!$QD$Q!sq%Q!t|-!uC%!sE0PO!{P6[p+01Tp!vN'Q!{P/!sB$!tR$P!{P2Up!yM'4!s>5P!{P@X!{P'g!{P,W!{P9Z!{P'h!{PQg!vo&U!zX4V!{P+h!{PN!sv'S!sv4T!{P+h!{PQ!y4$Q!y48R!y4&i!u9$!y4+!{:%!y44R!sg5!$Q%$S3j!sF+VQ!st%TO!{53S!y`+!sO0S!yA2!sX0!tm%k!tc$!tm+W!s]+!tm0S!sg5U!tA+!$N^$Q!sq%U!tj-!u1%!sE0TO!zy4_p+01Xp!v:'U!zy/!sB$!{=$T!zy2Yp!xv'4!s>5T!zy@\!zy'l!zy,[!zy9^!zy'm!zyQl!vm&Y!z%4Z!zy+m!zyN!sv'W!sv4X!zy+m!zyQ!x903[!x9%X!xw+!vf$U!xw4V!xw5!$NJ$S3n!sF+!s@'V!yz&o!t%&!zs2W!yX+!s\&!sO%W!y90!tG'W!tG5Y!sf+W!tD/W!tD&p!sJ$!zM/n!sR-!sE%X!zK3cp+01\p+01Z!se%!zK-!sB$!zg$X!zK2]p!xH'4!s>5X!zK@`!zK'q!zK,_!zK9b!zK'r!zKQq!xA&]!yS4^!zK+r!zKN!sv'[!sv4\!zK+r!zKQ!xT'Y!xT5!$KN$S3s!w&$!xW/Z!xW&t!sM$!yu4[!y5+!s\&!sO%[O!#5f7]!sT+[!t2/[!t2&u!sJ$!yc/s!sR-!sE%\!ya1gp+01`p+01^!sc%!ya-!sB$!y}$\!ya2ap!w^'4!s>5\!ya@d!ya'v!ya,c!ya9f!ya'w!yaQv!xi&a!xi4b!ya+w!yaN!sv'_!sv4`!ya+w!yaQ!xB-!$CP%3x!wF%!xE-]!#5H'_!xB/!sO$^!sO/^!sO1g00e>S3yp+01hp!x7'fp!xS'RO5Q1Z!%%2$!sr%1!%%K:!si,O3O4!sm$O3O3Q!t'%i!t01!t'$P!t'Q!si%!t''gO3O3g00f!z4$j!t21!t,$N!t,Q!si%!t,'h!t,&h;S3z!%+B+p+0!#I~$mp+01l!sv?k!s{$!sv'iO3p!|R0dQ!tt%Yf1p!#NJ&Pg00iYS3{g00j9S3|O1Q11Q3|O1g00jeS3}Q14!s3$kCS3~!s3+aS40g00lES41!s;'m0S42g00mOS43Q43g00moS44g00nOS45!%#l$o:S46!{%$qO2S47g00o]S48Q!s<&^O2S49O4g010DS4:O7g010dQ!t6&Q44O2S4;g011Ff0f2g0128S4<g012RS4=g0132S4>O2Q1`Q!s6%Rf0!|,$4>O3dg014>!tO%f1O3O4S4?i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!#W`$!tz$f0i257__arith!sD$5S4@fqQ4<!u[,AO!$ra$F!x7+dQ1!$KH$g014]S4B!s@86?S4C!x4+!s@+!#5&+!s>,!#5&$!#8T&dO!#>:'W!sI+2!%/@-!sE$z!sB/!tk%g017\S4D!sl%1g0195S4EQ1!$RU$S4FO3!#37-!sp&!sc$np+01e!tt+!uK%!s;3!uF$h!s;1!uF+!s>,!uF1e!uF2e!uF>e!uF/nQ!uA%eO1Q!u13Q!#9_'o!tJ+f!sS%!#9_,!sB$d!s'$!t{2!~\$fQ!#9_3!s>$d!#9_?l!#9_%4G!#9_+k!#9_8n!#9_%4!$%|P!t$$!t\$!#8g3!$;`$O2Q4!$&&M!sv+g!sv4h!#9_&4!$&0QFp+0!#=d%!yK121!s~&!yK0k!s;1!w6+!s>,!yK1h!yK2h!yK>h!yK-21!yK&h!yK:!tr%!xZ%!tr2l!s;1!tr+!s>,!tr1i!tr2i!tr>i!tr/2!tr&i!tr4Q!{='23!tH+!#9a%!{=,!sB%!{Y$h!ty2mp!y:'4!s>5h!{=?20!{='I!{=,o!{=822!{='J!{=QI!zE&m!zE4n!{=+J!{=N!sv'k!sv4l!{=+J!{=P!y4%4!s{$!y42o!s~&!y43!s>,!y41l!y42l!y4>l!y4/5!y4&l!y48!t[$!}/%m!t[4!s>-!t[1m!t[2m!t[>m!t[/6!t[&m!t[2!zg,7!tF+n!sO%!zg-7p!{''l!tw21p!xd'4!s>5l!zg@4!zg'K!zg+23!zg96!zg'!$3FP!t$$!t\$!yo322!zg+!$3IM!sv'1o!sv40!zg+!$3OP!xu%!z?%!xu53!t%&!xu220!xu1!sI%!xu9!sB+!xu$9!xu%20!xu6!tD+4!vQ$!tD51!tD21!tD>1!tD/:!tD&1!tD0!z9,;!tD+!yR%!z9/!sB$!s0$0!v;25p!x6'4!s>50!z9@8!z9'M!z9,7!z99:!z9'N!z9QM!z9&5!yA46!z9+N!z9N!sv'3!sv44!z9+N!z9P!vO+6!s~$!x^54!x^24!x^>4!x^/=!x^&4!x^5!t&'5!t&25!t&>5!t&/>!t&&5!t&-!y`,?p+028!uK+5!y`/!sB$!y|$4!y`29p!w]'4!s>54!y`@<!y`'O!y`,;!y`9>!y`'P!y`QO!xh&9!xh4:!y`+P!y`N!sv'7!sv48!y`+P!y`P!xD+7!xD28!xD>8!xD/A!xD&8!xD3!sp'9!sp>9!sp/B!sp&9!sp+!y4,Cp+02<!vX$!sI%!y4-!sB$!yP$8!y42=p!w1'4!s>58!y4@@!y4'Q!y4,?!y49B!y4'R!y4QQ!x<&=!x<4>!y4+R!y4N!sv';!sv4<!y4+R!y4T!sg$;!x2><!x2/E!x2&<!x21!sO$=!sO/F!sO&=!sO&!xY,G!wE$!u}$!sG%!xY-!sB$!xu$<!xY2Ap!vV'4!s>5<!xY@D!xY'S!xY,C!xY9F!xY'T!xYQS!wa&A!wa4B!xY+T!xYN!sv'?!sv4@!xY+T!xYQ!wi$?!wi/I!wi&@!wi'!#_?12!vH$J!sQ%!#_?<2Hp+02G!#_?%2FO3!w;$p!xO'@!#_?$26fOp!#EU%20Q4@fzQ!#[@/!t8%@Q!#RI0!s;3C!t'+!s;,!x{+!s>,!#;u0@!#4a1@!{U>@!vA/J!vA2!vs/!s[&!sN$Kp+02A!u12!s;3!u1$E!s;1!u1+!s>,!u11A!u12A!u1>A!u1/K!u1&AO!#Zy=!xQ%!tJ$!tl$B!}C/!sB$!|n$A!t{2!t/$C!}C5!#9#%!}C?I!}C'U!}C,H!}C9K!}C'V!}CQU!|K&!$C~32G!}C+V!}CN!sv'!$Kg32E!}C+V!}CQ!vG$M!vd+!yK-N!t8$!yK2H!s;1!w6+!s>,!yK1D!yK2D!yK>D!yK/N!yK&DO!#Zy>O!ur&!tr0I!s;1!tr+!s>,!tr1E!tr2E!tr>E!tr/O!tr&EO!#Zy<P!tH+Gp+02F!{=/!tL%!sh%!ty1Jp!y:'4!s>5E!{=@M!{='W!{=,L!{=9O!{='X!{=QW!zE&J!zE4K!{=+X!{=N!sv'!$N032I!{=+X!{=P!y4%Q!vd+!y4-!~F'!y43!s>,!y41H!y42H!y4>H!y4/R!y4&HO!#Zy<M!u[&!t[3!s>,!t[1I!t[2I!t[>I!t[/S!t[&IO!#Zy:T!tF+Kp+02J!zg/!sB$!{'$I!tw2Np!xd'4!s>5I!zg@Q!zg'Y!zg,P!zg9S!zg'Z!zgQY!yo&N!yo4O!zg+Z!zgN!sv'L!sv4M!zg+Z!zgQ!xu$O!vd+!v|1!xb$L!xu5L!xu2L!xu>L!xu/V!xu&LO!#Zy=Q!uG&!tD3M!tD2M!tD>M!tD/W!tD&MO!#Zy8X!tD+!v#$N!z9/!sB$!zU$M!v;2Rp!x6'4!s>5M!z9@U!z9'[!z9,T!z99W!z9'\!z9Q[!yA&R!yA4S!z9+\!z9N!sv'P!sv4Q!z9+\!z9P!vO+S!vg1!x^+P!x^2P!x^>P!x^/Z!x^&PO!#Zy;Q!t&2Q!t&>Q!t&/[!t&&QO!#Zy6\p+02U!uK+R!y`/!sB$!y|$Q!y`2!vw$S!y`5V!tL&!y`>Y!y`'!$Z}+2X!y`9[!y`'!$Z}P4!$Z,%2V!xh4!%`T%4_O2Q4!$[$M!sy+T!sy4U!yc+!%\oT!xG$S!xG2T!xG>T!xG/^!xG&TO!#Z|9U!sp>U!sp/_!sp&UO!#Z|4`p+02Y!v[$!vr$!y7/!sB$!yS$U!y72Zp!w4'4!s>5U!y7@]!y7'`!y7,\!y79_!y7'a!y7Q`!x<&Z!x<4[!#3q'a!y4N!sv'X!sv4Y!y4+a!y4S4_!x$9X!x$/b!x$&XO!#Zr4Y!sO/c!sO&YO!#Zr2d!w;$!us$!v2$!xO/!sB$!xk$Y!xO2^p!vL'4!s>5Y!xO@a!xO'!$]^+2`!xO9c!xO'!$]^P4!$\f%2^!wW4_!xO+!$]^M!sv+\!sv4]!xO$S4d!syF!xR3z!vb+!wl'f!wl&\O!#Zu9ip+02g!sQ%!#Zu=ep+02d!#Zu&c!#Zu$ap!x;'\Q1fp+02Sfj!u]$4g019RS4eQ3|g01:2S4fg01:^S4g!sD%;G!s-%<0!s-&Q!&:]$2g01<oS4h!s=%=XS4ig01>7S4jO1O2S4kO3Q!sE$Q4jO2S4lO3S4mg01>VS4nO2Q3{Q3|O1O3Q!$<M'1?BS4o!sy%?`S4pQ14f2O2S4qf1Q!$<g%O4S4rQ!$<g'1@>S4s!$;R+2Q43!s%$4Q40!s=9!$<e$1@bS4t!u~$!&=&%2S4ug01AES4vg01AlS4w!u7$!sL%<O2S4x!$='&aO2S4yO3S4zO4Q!$='%BOS4{Q4!yR$!tK>Q4xg01C1S4|Q4u!se&S4}O8Q4;Q4?!$<b$!$<V$!$<M$i264__x1pB0126i274__x2!s4$7!x9%!$dP$f1Q1Wf0Q!&Hd'f1f2O2!zR-6!s+$7f0!{+&!~[&1p!#Kz$!$=F$!sy'4Q!y2$Q4fQ!y$$!x@'i!s%$jO1O1S4~O2S50!sG'kQ4lO3O3S51Q!xV1S52!xY'Q!xT$Q!xE$!xT%3O2S53O4S54!xJ'Q!xEVQ!wx&!s+%uQ!wh$55!w{'fO2S56O3Q4|!sJ-!xM%!&M~%2S57O3S58!w]&Q!x?+!t\WxQ4vQ55!sr4!u9FxQ!tx'!tZ+O8!y8=!y0%!y$%i284__x3!s4$8!x;,1V!&<d%!&N^$S59!v1$!s8$f!#EQ%!y\,2Q!&OB-f2!sR+3f4O2S5:!yn-!yt2!s+$8f0Q1_!yu&!z#1]p!#^H&IO5!z1&!y>&!y9+!~M&!x|,!vR@7Q48Q56!w/+!vC9!$E|&fO2f0!tF%f~!#iI1g!#6$&O!#`q,!s;3C!#6W'!s;,!#;R'!s>,!#JE0\O!#C-0!$X$$!#>+8!sB'!ta%!#8m-EQ1!%\a$S5;!#iT<hp!#:C&!u<-!s;3!u<$b!s;1!u<+!s>,!u<1!%pK&VQ4d!u29]!u2/h!u2&]O1Q!u#3Q!#?s'i!t@+`p+02_!#?s-!sB$^!s'$!tq2c!sW$!#?s4!s>$!%nl<p+02!%no&5<!#?s+e!#?s8!%nu&5=!#?sO!t$$!t\$!#>{3!%n{'!syE!sv6!$Xv32!%o%'!svCO!#?p1!wh$j!w8$!yA2k!vy&!yA0e!s;1!w6+!s>,!yA1`!{W2`!{W>`!yK/k!yK&`!yK:!tr%l!v+$!tr2f!s;1!tr+!s>,!tr1a!tr2a!tr>a!tr/l!tr&a!tr4Q!{=+m!tH+dp+02c!{=/!sB$!{Y$b!ty2gp!y:'4!s>5b!{=@!%n]&5>!{=,i!{=9!%nc&5!%^pP!t$$!t\$!zE4!%ni'5!%^vM!sv+e!sv4!%no'5!%^|P!y4%n!w8$!y42i!vy&!y43!s>,!y41!$V41!sI%!y4:d!y4/o!y4&d!y48!t[%!}/$e!t[5!s>,!t[1!$UI1!sI%!t[:e!t[-30!t[&e!t[2!zg+31!tF+hp+02g!zg-!sB%!{'$!tw3kp!xd'4!s>5f!zg@!%n7&5@!zg,m!zg830!zg'A!zgQ@!yo&!$L632!%nC'!syE!sv6!$V=32!%nI'!svC!zg3!xu$l!w8$!xu5m!v|&!xu3!$Ts1!sI%!xu:h!xu/3!xu&h!xu6!tD+!|E$i!tD5!$TE1!sI%!tD:i!tD/4!tD&i!tD0!z9,5!tD+!v#$k!z9/!sB$!zU$j!v;2op!x6'4!s>5j!z9?32!z9'B!z9+31!z994!z9'C!z9QB!yA&!$K`330!z9+C!z9N!sv'!$U932!%mx'!svC!z92!vO'30!w;$!x^5!$So12l!x^>l!x^/7!x^&l!x^5!t&'!$S>12m!t&>m!t&/8!t&&m!t&-!y`,9!xL$!uK+o!y`/9p!y|'n!y`133!w]+4!s>42n!y`@6!y`'D!y`,5!y`98!y`'E!y`QD!xh%3!$K/334!y`+E!y`N!sv'!$T2332!y`+E!y`P!xD+o!xD130!xD=!sB+!xD$;!xD%30!xD3!sp'1!sp>1!sp/<!sp&1!sp+!y4,=!wx$!vX$!vo$!y4/!sB$!~{%!y427p!w1'4!s>52!y4@:!y4'F!y4,9!y49<!y4'!&aLP!t$$!t\$!x<48!y4+!&aRM!sv+!$S,336!y4+G!y4T!sg$3!x2>4!x2/?!x2&4!x21!sO$5!sO/@!sO&5!sO&!xY,A!wE$!u}$!v<$!xY/!sB$!xu$6!xY2;p!vV'4!s>56!xY@>!xY'H!xY,=!xY$S5I!x\4@!x\'!$fgP!t'$!t_$!wd4<!x\+!$fgM!sv+!$R%33:!x\+!$fgP!wl%7!wl/C!wl&8!wl&g01CXS5K!wq&!sB$=!w,+:O4S5L!wt,!sE$9!s'$O3S5M!w_0>!s]$!ww$S5N!sA59!wz$S5O!w};A!w}'!%i~+3@!}X+S5Q!w}0C!w}'!$N/AS5S!x$3!%j+%3>!s~%T!w30!$Ho$O2S5UQ!t&EV!t#8<!t#%W!t#0=!x4&S5X!t#FYO2S5ZO2S5[O2S5\O2S5]O2Q5K!x8&DQ1KQ!'6[$m!s9,LQ5IQ1!sc$^Q1WQ1g!s4&_O3S5`!sR-!wt+3S5a!sj/!y7%;!'+n%]O1S5bO3S5c!sc2:!sc&d!sc5:O1Q!s[%eQ!#Uv&!t@1f!s;/!sp'!}W$hO2S5iO2S5jO2S5kO2S5lO2g01D3S5m!#q?$+03!t?$E!v$-p!#M3%33g01EP!sO,!sE%!#cXa!#g+$!#i-$KO2S5ng01G0S5o!s?-PO2S5pQ5nO3!#gR%p!#d1C!#g'$!x9$2S5q!sk$!#d<&Q1VQ5qg01GSO2eO5O9Q5KQ5`Q5lQ!v%:5^Q5_!v%$g01Hn!s@+<Q1LQ1R!sU$O!vE$<O2!sT,2g01J:S5r!#8^%!xB$jQ1lO2S5s!uS$4!v`4!#rW+!#m3^!#qz'GQ1JO1S5tO2S5u!#m,%u!#ksPx!w<$!wZ$!w`&u!t,'!yt$vO3!s6'!{}$wO3!#l<'!#l:F!v$&!w|$f0Q5tO2f1O2Q1Vf1!&bf%2!t9$!t-$!#rI;3?p!#5m&0!#rD&i291H!s1$9Q!wN,!wC+!wF6!#qSb!vK%7!#uH&5x!#oxN!w'0xQ5vO3S5yQ5wO3S5z!sK'v!s7$!#rA1!sa&7Q4uO3!wGR!#pS4!%5Q%!|W&!wI$1!wI,S5{Q5_O2!#pB%Lf3f!#;g%!wa5!s+$8f0!|6&H!|6%>!wv'2oO4!wq%!wl%O8g01KM!#3o,!|]$!x'4!|E4pQ14!yL$!x+`!|C+!'<yj!s%8IO1!s$aS5|O2!z#$!#}0&S5}!z#+5}!xeC!xS%Q5|!xJ&0!|m/!s@&5{!x=1!|r,2SO2!wz0!#6B&aQ5kp+01D!s4$cQ5jfj!s1$dQ5iff!s1$eQ5hfM!s1$fQ5gp+01@fbO4!s$/Q5Le!sH$MQ5]!#=4,p!#A$&3S5~!#;h49!#<M%eO1O3S60Q1mQ!sN%!s2%!#;d,!sl&61Q61O2S62O2S63O2S64O2fIQ5KQ60Q64f0!tV$~Q63!s<,2!s<%!sc$fEfE!u//M!u/%NQ5\fw!s1$OQ5[f=!s1$SQ5ZQ!#@j05QQ2:g01Ll!{Y%,2A!$bt>3G!{{$!$-}%3EO3S65!#C]%!&-]$S66!u\+Cf4f3p+02hf2!|P0g01NQS67Q28f4O1!'Ez%qQ2!s8,O2p-0!~q,!$%[;~O1S68O2Q51O3!$%E269!#6VLg01O6S6:!}l\i!{y%!#:|'g01OZS6;!s`7f5O6!$%/b!#73$7Q!#<E'x!$&-g!#7w'w!#@}%7!#=DP7!s[$y!$&-,!#8SNi2:4__p!$0T$:!xq01!#WU$if1O2f3!#8l&f3!#=G-!s7%1YO2f4!s7&qQ1Lf!%05$!$&+3!#8z7!s+$:f0Q1l!~<%!#SW'!{Y$f!#]-$p+037O7!#=}&;4cstr!s4$;!#4D$f1f0O=i2<2L!$2d$<i2=2L!uP%=i2>2RW!s2$>!s+$0!s+$1!}^$VQ5Y!}^3TQ5Ug01P>S6<!}a-65Q!}#3!%O-$3<!$+6$h!t~$1NQ12Q1!$3<$ZQ1!#6L%HO3S6=!vE$[f1!uW%BO2S6!#u2$W!sz$Q!$;L$WQ1[f2O1Q1_f2O1O2S6?O2S6@!%PL'f3!%PI?3Kp+03J!#3B&IO3O3S6AQ1Vg01QcS6BQ1U!~[%S6Cf9O2S6Di2?3IV'!wZ$?i2@3KV2!s3$@i2A3KV1!s3$Ai2B3IKV!s3$B!ut$!uc$2Q13!yT'ZQ16g01S>S6E!v$%!#QQ%6Fp+03LO3S6!%FW$[Q!sH+2f1O4O1S6Hp+03FO2S6I!v9,G!v9-!sZ,3f2O4S6JO1S6KQ1_Q6J!vM%LO2S6M!vM+!sX,4f3O4!vZAOp+03N!vZ'M!vZ%NQ1VQ!vU$!sr,5f4!u$%OO1S6Pf=O2S6Q!v^%!vW%!vP%!vI%i2C1z!s1$Cf0!vK2!sz+!s/$3!v,+!vS%R!td$O3S6S!vS2!sU,!v$$!v`'T!xc%2S6U!v`,J!v`7!sg,!v7$!vm%VO1S6W!vm$V!vm%XO2S6Y!vm5!se,!v&$!vzE!uA$Q!vz'P!vz%ZQ!#:=$?!zN%[!#:@/!s;&\O2S6]!#4P+!$<+,!#I=a57!#9A/S6^!#7{B!#I_-}!#6rP!u7,1V!xQ$2S6_!$@#$!#6e$f2f3O2S6`!#67@!#3Z$NfBf7f?f4!$9,&!#5k$!zi5!wn,6f5O4!zv'aO1S6bf@O2S6ce!tp$?!s+$@!s+$A!s+$Bi2D2nk!s2$Di2E2A!s2%Ei2F2p!s2%F!~>$2i2G1pi2H1an200112G01012112H12C!sP$!&B,$2!sF3G1!$we$np!#xy&lp+01NO4!#6K+6=Q6>Q6@Q6A!#9u%9!y:&8!#@T$S6dQ1WQ6Cg01S^S6e!#5;'O2O2S6f!}Q;!#4t76GQ6IQ6MQ!~Z%1Wf=!t=&<!t='g!t=$PQ6eQ6O!t4'h!t4<!~Z46SQ6UQ6YQ6ZQ6[Q!{F/!{L4!$DR%!s+%p!}h$O2S6if2!$J%+f1!sG05O2S6jf3!$JJ,6kO4S6l!#VviuO3S6m!#QR,!$Dj$bO2S6nQ49O3S6o!#A`f6o!t3,57!t6'=O2S6pO3S6q!#AnO!u%%!s[+S6r!#AoRI4__x!s@%Ii2J4__x5!s4$J!x03!#X8%!~H%sQ1Wf!#u@'!sA%!%?#$S6tQ5:!s;+!#BS%Wf!x3$!$E0B!s+$I!s+$J!~w'6f7!zl&A!#6?$ufBf>f3!#A}&!#30+1Wf@Q!#6^$v!{6$b!{6$a!{6'w!~w<!~q%!~k%!~e/!~[~!~[+q!#@C$x!~1`q!#=I$y!}he!}_4!}%&f1Q4qO!#:?g!#K9g5p!#K-[!tO+S6z!|>K!{k+!xg%!w;$!$nH'1qf!{A>S6{!#;'+?p+02P!#\,/!zz%q!#:[$|!zb~!zb\6dQ1rQ!'o?%AO1S6}O2S6~O2S70!zv_6gQ!sl%1!zwY!#_G/!#BY$@O1O1S72!#BY/@!#;-%73g01U9S7!#G7$!$N,$7!'lC$q!#GJ$!#Of'!sA$6!s4'op+03!'dA$!xX1S77g01UjS78!v@$uO2S79!$QG&sO2S7:!sk'uO2!s?'v!sl3!xt&!sY&<g01VRS7=g01VnS7>!t&%f1O3pB0000i2K2Ha!xV$KS7?Q7<Q7=!si'!t'/!sF$@Q!uh%!'`]$S7A!uh,SO2S7B!s`'p!uv,!uh$U!s9$!tz3CQ!uc%!xu$7DQ!uX+6}!uX+6~!s\3E!ts&!uC%6}!uC,!u='F!u=0!sh0!sF$G!u=&T!wd&H!u=,TO2Q!wt2V!wt8I!v%,!sj$JQ7B!s`3U!s`8Kp-0!s%2Q!#;j2!s%$!$_B>!s%168O1S7LO1S7M!#dY,2!s`07LO2Q4lO3S7N!#]D%S7O!t4&!s/~!s/I!#^v'!s$A!#D+76k!#Cz8!#9n/!#D2&7O2O4f7!#DF/6O2f7!sh,O4!#:?a!#D15cO2S7P!#D1$7Q!#:XHg01WRS7R!t88!#ac9!#a%99O6!#FBG!$cr'N!#5?$SQ56O3S7T!uG$!#m8X!+&kCS7UO2S7V!#<=&7WO7!uVR:!uVC!u8$g01X6S7X!ua$!uC%sO2S7YQ1:Q1tO1O3S7Z!tU+[O7!#cWb7Q48Q7S!sy+\!suC!x\:!x&M>O2S7]!z#&^Q4|Q6!#~r+!zs@nQ4|Q7]!#dk&7!tyZ!x#Q;!x#D!u:$!y3+!y0T<!t/J!xe'!xbk!vf'S7_!vg~!vg,=!u^DQ!vga>!t/J!vgsP!vg+`!#S9`n!tm0!#nge6p!#of'6n!#J_O!#8o$!#47$7YQ1B!$$C'S7a!#nu$!s$1!#T:L!s+$I!s+$Ji2L4__x!sF%Li2M4__x!sN%M!s+$:i2N4__p!#m;$Ni2O4__p!$rw$Oi2P4__p!t2%Pi2Q4__p!#U+$Qi2R4__p!t$%R!#@`J1VQ6sQ6tO!&@L$mf8Q1VQ1Wf!$>Q$S7bQ7!&N~&f9Q1VQ7bQ1v!$&=$!'9+%8O!&GY+f7Q1^O2f5!#a`$6f7!sO%!t&$!#D-$Wf!$Fi$S7c!t&->!t&$c!t&39!sc+!#_7&!%d4$S7d!sc-B!sc$d!sc3!+H{$f;!'v`%!se&5t!+I>/:f;O2!#FS3!s+V!#X@=!s+$L!s+$M!s+$:!s+$N!s+$O!s+$P!s+$!#k`$R!$HU$5|p+03!&QL&q!s3-!s@%V!s@/V!s@/UO2S7e!sC,!s6$f!s0$!sl$!sW$p+03Yp+03X!#Mb%J!#>8$gfKfGp!%rJ&<p!%LN&Mp!%8R&ap!$eW%!$<;$JOG!#RS$i2S7__sat48!s7$Si2T!s7&9!s7$Ti2U!s7%5!$:]$Ui2V!s7&1!s7$Vi2W!s7&!|d%Wi2X!s7&!|o%Xi2Y!s7&!#Sr$Yi2Z!s7&!#S}$Z!#T'$!s+$!zq$6v!#QC%h!#T2~!#T2AO!t>%<!s+$=!s+$!#x901!#x00WQ5XQ!#x'I;!#x'/M!#x'7GO3S7i!$~m$p!$G]$W!#x6%!$~u%S7j!{z%!#x+-aO!%#,%6?O2S7kQ6AQ6Di2[3IS!#w-$[i2\3SSZ!s3$\i2]2ES!s2$]i2^3IN!s3%^!tv$!#V42!#s`%Fp+03KO3S7l!to,DQ1WQ6H!tk+m!tk,6K!tg/LO2S7nQ6NQ!#u0%[!tY%!tS%!tL&B!#u'9Rp!#vH$S7o!tI,G!t3$T!tI+p!tI-W!tI/XO2S7q!#j:5!#P8150Q4m!$,g3!#r}M!#rPD!#:|?57Q4vQ!%4g'!#rze6_!%,P%3Q59O3Q!#rlHL!#rl9!#r9&[!s+$\!s+$]!s+$^!}Pskp!$hp&ip!&wt&!|='7iQ7jQ!{K&f!yb<!{077lQ7mQ!zE&h!zEM7oQ7pQ!yZ8!w/&!$3{+!#o{a!#Rb-6nQ56!#@q'!#BXe!#o_+yO3S7r!%4z'!#o_5!#DYYvQ7r!sr3!#o~$!#BlZ!w23!#AD$!#og$!$T7$7s!~Y+f3!~X-!#oo$!{g$6!sW&!%69'5:Q1Wf5f6O2S7t!$3+M!#p-/Lf6f7Q!#oz&f4O8!|@1w!|@~!|@Zx!|@]y!|@e!#oF-!$Q+au!#o4r!$QZ4!#n_M!#m|&L!#m|%1c!#m|1!#mr&!xz~!xzS!#mT%!xzW!#mI%!xzT!#mI/72Q73Q75Q77Q79Q7;Q7?Q7@Q7AQ7CQ7DQ7EQ7FQ7GQ7HQ7IQ7JQ!#g,&Q!~s2!#=a1!#f9%MO2Q!#f4,u!#df&u!#df-!$%P8!$R9$3f5!#dP,!#d\D5Q6jO4f5!#e8&i!sf/!#dNi7T!{YJ!#Xng7O6Q!#b7U8O6Q!#a?H!#`jE!#[PD!#X1+!#U^-!#9fX!s+$:!s+$N!z'97s!#RM%!#nv$Wf!$pO$S7v!#RM,7Q1VQ7v!#RM26!s0+5!s0+7!#O}$7t!#R@H!#QzB!#Qn%f0Q7eQ!#P`3Q!#PJ6Up+02iO<!#4`,S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#O10!#N~&!#5>~!#5>;!#N~B!$UH-i2_3SNS!s?$_i2`3_H!#Zn$`!tD-000!tD%00!#v%'9i2a3_H!$IL$a!sS+1!sS;b3_H!s3%b!sSEc3Z!tb&c!sSEd2_H!s2$d!sREe3W!t#&e!sSEf3R!sS&f!sS?212Hi2g3SS!xD%gi2h3_H!#^G$h!veC!w3I!w+I!v}I!vJKi3W!uH&i!sSEj3R!sS&j!vJEk3SSV!sS$k!uuX0!uu_i2l3Z!tM&l!vJkm3W!sy&m!sSEn3R!sS&n!vJC!s+$[!s+$?i2o3IZ'!s3$oi2p3N!w8&pi2q3N!sy&q!vDCi2r3NS!#85$r!sSEs3NS!{k%s!uPEt3NSR!s3$t!sSEu3NS!#9j$u!sSEv3NS!s3%v!vRB9i2w3LO!uW%wi2x3PV!vF%x!udEy3PD!s`%y!tbEz3PD!v9%z!sSE{3PD!v9%{!sSE|3PD!v9%|!sSE}3PD!s3%}!sSE~3PV!uW%~!sSD303PV!uW$30!sSE13PV!uW$31!sSE23PV!uW$!%A$%!sS@33PV!s3$33!sSE43GHL!sS$4!sSE54SP47!sT$5!sTE64SP16!sT$6!sTE73G!$^2$37!zpD383AHIpB2138i393ALO!s3$9i3:2KP!sl$!#Bk$!#?14!$P+03;2Z2!sV$;i3<2Z!tP%<i3=3INZ!s3$=i3>4STO!s}%>i3?3LO!xU%?i3@3LO!ss$3@i3A2H!s2%Ai3B2LE!s2$Bi3C4FSTK!s4$Ci3D4FIMG!s4$Di3E3SGN!s3$Ei3F3GEO!s3$Fi3G2k!t5%Gi3H2kv!s2$Hi3I2bz!s2$Ii3J2!#<a$3Ji3K2pd!s2$Ki3L2p!sV%Li3M2lo!s2$Mi3N2sp!s2$Ni3O1m!s1$Oi3P2m!up%Pi3Q2F!ty%Qi3R3LB!y4%Ri3S2L!tj%Si3T3st!sd%Ti3U3RN!uF%Ui3V4RNGs!s4$Vi3W3Lay!s3$Wo").
Qed.

  (* ===================================================================== *)
  (** ** the middle pieces (head, prev, window) in one shape *)

  Definition mid_pieceC (RAp RAn : Z) (fld : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs -> Z) : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd NS : Z) (Q : machine_state -> Prop) (m : mem)
           (zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
           (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG sp pv pd ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG NS NS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
        x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz opq)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.DC_SIZE ->
      0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= fld c < 2 ^ 64 ->
      (fld c <> 0 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz RAn) (wz (sp - 192)) y3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                    (wz opq) (wz (fld c)) (wz zf) y13 y14 y15 y16 y17
                    (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888))
                    (wz (NS + 112)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72)))
                    (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
               F (wz zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      (fld c = 0 -> forall a0 : word,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (dc_jms RAn sp pv NS y1 y3 y5 y6 y7 a0 (wz 0) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (dc_jms RAp sp pv NS y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m).

  Lemma mid_fHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fH -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  Lemma mid_fPC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fP -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 (wz (shadow_of (NS + 120))) (wz (NS + 120)) v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  Lemma mid_fWC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fW -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 (wz (shadow_of (NS + 120))) (wz (NS + 120)) v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  (** one middle piece and its optional free *)
  Lemma dc_ostepC : forall (RAp RAn : Z) (fld : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs -> Z), mid_pieceC RAp RAn fld ->
    forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock)
           (m1 m : mem) (sp lo pv pd NS : Z) (o : option (N * ablk3)) (iS : N) (bz kv kS : ablk3) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
           (y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
           (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) -> fpk Lay RNGs RNG ->
      AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL iS = Some kS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
      In [AFREE_PC; RAn] (al_U Lay) -> 4096 <= RAn < 2^63 -> RAn mod 2 = 0 -> RAn <> AFREE_PC ->
      In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
      In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
      NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
      apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
        x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> fld c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o ->
      (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m' : mem)
              (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
         fpk Lay RNGs RNG' ->
         AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
         apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m1 m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
           (dc_jms RAn sp pv NS r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 FR fc m')) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
        (dc_jms RAp sp pv NS y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR fc m).
  Proof.
    intros RAp RAn fld PIECE Lay RNGs RNG d st LO LBL FK m1 m sp lo pv pd NS o iS bz kv kS rest c v0
      v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR fc Q
      GEO SGN FIMG FSTK LE HA LR OS BS MI ST LOA LOS STOP U2 RAR RA2 RAN INZ Z1 Z2 IKV KV1 KV2 ES SSZ KP FRM ZFC OPC NC
      EF K.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof GEO as (_ & SP16 & SP47 & _).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (dc_factsC Lay RNGs RNG _ LO LBL FK m1 m sp lo pv pd NS bz kv kS GEO SGN FIMG FSTK LE HA LOA LOS STOP INZ
                Z1 Z2 IKV KV1 KV2 INS ES SSZ KP) as (FP & SFP & ZSV & ZNS & KSTK & KPV & KNS).
    destruct (oval_factsC Lay RNG _ LO LBL FK m _ o HA OS) as [OVR _].
    assert (NSR : 0 <= NS <= sp - 192).
    { destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ kS HA (ZdEndA5.In_LBL_heapA LO LBL FK kS INS)) as (BK & BN & BT & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      destruct BK as [[B1 _]|[B1 _]]; lia. }
    destruct (dc_ofreeC Lay RNGs RNG d st LO LBL FK m1 m sp lo NS RAn o rest gp
                (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
                (wz (shadow_of (pv + 80))) (wz (NS + 16)) (wz (shadow_of (pv + 72))) (wz (NS + 96)) (wz (shadow_of (NS + 112)))
                FR fc Q LE HA LR OS MI ST LOA LOS SP16 STOP FSTK U2 RAR RA2 RAN NSR KP K) as [T1 T2].
    unfold dc_jms. apply A_zallocA.implMDA_prefix.
    eapply (PIECE RNG FR fc sp lo pv pd NS _ m ZF0 0 c v0 v8 v16 v24 v32 v40 v48 v72 v80
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
      [exact GEO| exact SGN| exact FP| exact SFP| exact ST| exact MI
      | unfold A_dcStmt.adcA_frame in FRM |- *; exact (KSTK _ _ FRM ltac:(lia) ltac:(cbn; lia))
      | exact (KPV _ _ ZFC ltac:(lia) ltac:(cbn; lia))| exact (KPV _ _ OPC ltac:(lia) ltac:(cbn; lia))
      | exact ZSV| exact (KNS _ _ NC ltac:(lia) ltac:(rewrite A_dcKitA.dc_cells_sizeZA; lia))
      | exact ZNS
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia
      | rewrite EF; exact OVR
      | intros NZ; apply evtF_done; rewrite EF in NZ |- *; exact (T1 NZ y5 y6 y7 (wz 0) (wz ZF0) y13 y14 y15 y16 y17 y28 y29 y30 y31)
      | intros Z0 a0; apply evtF_done; rewrite EF in Z0; unfold dc_jms;
        exact (T2 Z0 y1 y5 y6 y7 a0 (wz 0) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ].
  Qed.

  (* ===================================================================== *)
  (** ** the walk: from the pending_buf slot to the state's zfree return *)

  Hypothesis FHH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fH.
  Hypothesis FPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fP.
  Hypothesis FWH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fW.
  Hypothesis FSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fS.

  (** what holds at the state's zfree return *)
  Definition dc_wpostC (Lay : alayout) (RNGs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock)
      (m : mem) (sp lo pv NS : Z) (F : list N) (gp : word) (FR : bvmap 5 word) (fc : bv 32)
      (pr : unit * DS) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    snd pr = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d))
    /\ fpk Lay RNGs RNG' /\
    exists (m' : mem) (r1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
      ms' = dc_jms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FS sp pv NS r1 gp u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 FR fc m'
      /\ AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) /\ rt_cellsA m'
      /\ apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m m'.

  Lemma dc_owalkC : forall (Lay : alayout) (RNGs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3)
      (FK : list ablock) (m : mem) (sp lo pv pd NS : Z) (bz kv kS : ablk3) (iS : N)
      (oP oH oR oW : option (N * ablk3)) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp : word) (FR : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) ->
    AHEAPa Lay RNGs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
    Forall (fun r => In [AFREE_PC; r] (al_U Lay)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC ->
    In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL iS = Some kS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oH ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oW ->
    List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oH -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oW ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNGs (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS)) d) st
         (dc_wpostC Lay RNGs d st LO LBL FK m sp lo pv NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) gp FR fc)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB) (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) a0 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP))
                  a2 a3 a4 a5 a6 a7
                  (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112)))
                  t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNGs (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS)) d) st
            (dc_wpostC Lay RNGs d st LO LBL FK m sp lo pv NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) gp FR fc)
            (dc_jms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB sp pv NS r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 FR fc m)).
  Proof.
    intros Lay RNGs d st LO LBL FK m sp lo pv pd NS bz kv kS iS oP oH oR oW c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp FR fc
      GEO SGN FIMG FSTK HA LR NDB MI ST RT LOA LOS STOP TRS INZ Z1 Z2 IKV KV1 KV2 ES SSZ BS OP OH OR OW NDF
      FRM ZFC OPC NC EH EP EW.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof GEO as (_ & SP16 & SP47 & _).
    (* the five free traces and return addresses *)
    rewrite Forall_forall in TRS.
    assert (T1 : In [AFREE_PC; A_dcStmt.A_DC_RA_FB] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T2 : In [AFREE_PC; A_dcStmt.A_DC_RA_FH] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T3 : In [AFREE_PC; A_dcStmt.A_DC_RA_FP] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T4 : In [AFREE_PC; A_dcStmt.A_DC_RA_FW] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T5 : In [AFREE_PC; A_dcStmt.A_DC_RA_FS] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    clear TRS.
    assert (RR1 : 4096 <= A_dcStmt.A_DC_RA_FB < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FB mod 2 = 0 /\ A_dcStmt.A_DC_RA_FB <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR2 : 4096 <= A_dcStmt.A_DC_RA_FH < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FH mod 2 = 0 /\ A_dcStmt.A_DC_RA_FH <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FH, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR3 : 4096 <= A_dcStmt.A_DC_RA_FP < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FP mod 2 = 0 /\ A_dcStmt.A_DC_RA_FP <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR4 : 4096 <= A_dcStmt.A_DC_RA_FW < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FW mod 2 = 0 /\ A_dcStmt.A_DC_RA_FW <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR5 : 4096 <= A_dcStmt.A_DC_RA_FS < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FS mod 2 = 0 /\ A_dcStmt.A_DC_RA_FS <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    destruct RR1 as (RA1 & RB1 & RC1). destruct RR2 as (RA2 & RB2 & RC2). destruct RR3 as (RA3 & RB3 & RC3).
    destruct RR4 as (RA4 & RB4 & RC4). destruct RR5 as (RA5 & RB5 & RC5).
    (* the ids: each slot's id is not among those freed before it, nor is the state's *)
    unfold ofrees in NDF.
    assert (AP2 : forall i k, oH = Some (i, k) -> ~ In i (oids oP)).
    { apply (oslot_apartA (oids oP) oH (oids oR ++ oids oW ++ [iS])). exact NDF. }
    assert (AP3 : forall i k, oR = Some (i, k) -> ~ In i (oids oP ++ oids oH)).
    { apply (oslot_apartA (oids oP ++ oids oH) oR (oids oW ++ [iS])). rewrite <- app_assoc. exact NDF. }
    assert (AP4 : forall i k, oW = Some (i, k) -> ~ In i ((oids oP ++ oids oH) ++ oids oR)).
    { apply (oslot_apartA ((oids oP ++ oids oH) ++ oids oR) oW [iS]). rewrite <- !app_assoc. exact NDF. }
    assert (AP5 : ~ In iS (((oids oP ++ oids oH) ++ oids oR) ++ oids oW)).
    { intros IS. apply (nodup_app_apartA (((oids oP ++ oids oH) ++ oids oR) ++ oids oW) [iS] iS); [| exact IS| left; reflexivity].
      rewrite <- !app_assoc. exact NDF. }
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    assert (NSR : 0 <= NS <= sp - 192).
    { destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ kS HA (ZdEndA5.In_LBL_heapA LO LBL FK kS INS)) as (BK & BN & BT & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      destruct BK as [[B1 _]|[B1 _]]; lia. }
    replace (map ZF (ofrees oP oH oR oW iS))
      with (map ZF (oids oP) ++ map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS])
      by (unfold ofrees; rewrite !map_app; reflexivity).
    (* -- pending_buf *)
    apply (dc_ofreeC Lay RNGs RNGs d st LO LBL FK m m sp lo NS A_dcStmt.A_DC_RA_FB oP
             (map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]) gp
             (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
             (wz (shadow_of (pv + 80))) (wz (NS + 16)) (wz (shadow_of (pv + 72))) (wz (NS + 96)) (wz (shadow_of (NS + 112)))
             FR fc _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl Lay RNGs) HA LR OP MI ST LOA LOS SP16 STOP
             FSTK T1 RA1 RB1 RC1 NSR (apres_reflA AI _ _ m)).
    intros RNG1 st1 m2 r1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 LE1 HA2 SO2 MI2 ST2 KP2.
    set (bl := d_blocks d) in *.
    (* -- head *)
    pose proof (lbl_relA_rems (oids oP) bl LBL LR) as LR1.
    pose proof (NoDup_bremsA (oids oP) bl NDB) as ND1.
    assert (OH1 : oslot (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) oH) by (apply oslot_rems; assumption).
    assert (BS1 : bmapA (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FB A_dcStmt.A_DC_RA_FH c_hd (mid_fHC FHH) Lay RNGs RNG1 _ st1 LO _ FK m m2
              sp lo pv pd NS oH iS bz kv kS (map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE1| exact HA2
      | rewrite ZdEndA4.d_blocks_sdA; exact LR1| rewrite ZdEndA4.d_blocks_sdA; exact OH1
      | rewrite ZdEndA4.d_blocks_sdA; exact BS1
      | exact MI2| exact ST2| exact LOA| exact LOS| exact STOP| exact T2| exact RA2| exact RB2| exact RC2
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP2| exact FRM| exact ZFC| exact OPC| exact NC| exact EH| ].
    intros RNG2 st2 m3 r2 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 LE2 HA3 SO3 MI3 ST3 KP3.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA3, KP3.
    (* -- prev *)
    pose proof (lbl_relA_rems (oids oP ++ oids oH) bl LBL LR) as LR2.
    pose proof (NoDup_bremsA (oids oP ++ oids oH) bl NDB) as ND2.
    assert (OR2 : oslot (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) oR)
      by (apply oslot_rems; assumption).
    assert (BS2 : bmapA (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FH A_dcStmt.A_DC_RA_FP c_prv (mid_fPC FPH) Lay RNGs RNG2 _ st2 LO _ FK m m3
              sp lo pv pd NS oR iS bz kv kS (map ZF (oids oW) ++ map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE2| exact HA3
      | rewrite ZdEndA4.d_blocks_sdA; exact LR2| rewrite ZdEndA4.d_blocks_sdA; exact OR2
      | rewrite ZdEndA4.d_blocks_sdA; exact BS2
      | exact MI3| exact ST3| exact LOA| exact LOS| exact STOP| exact T3| exact RA3| exact RB3| exact RC3
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP3| exact FRM| exact ZFC| exact OPC| exact NC| exact EP| ].
    intros RNG3 st3 m4 r3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28' x29' x30' x31' LE3 HA4 SO4 MI4 ST4 KP4.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA4, KP4.
    (* -- window *)
    pose proof (lbl_relA_rems ((oids oP ++ oids oH) ++ oids oR) bl LBL LR) as LR3.
    pose proof (NoDup_bremsA ((oids oP ++ oids oH) ++ oids oR) bl NDB) as ND3.
    assert (OW3 : oslot (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) oW)
      by (apply oslot_rems; assumption).
    assert (BS3 : bmapA (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) iS
                  = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FP A_dcStmt.A_DC_RA_FW c_win (mid_fWC FWH) Lay RNGs RNG3 _ st3 LO _ FK m m4
              sp lo pv pd NS oW iS bz kv kS (map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE3| exact HA4
      | rewrite ZdEndA4.d_blocks_sdA; exact LR3| rewrite ZdEndA4.d_blocks_sdA; exact OW3
      | rewrite ZdEndA4.d_blocks_sdA; exact BS3
      | exact MI4| exact ST4| exact LOA| exact LOS| exact STOP| exact T4| exact RA4| exact RB4| exact RC4
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP4| exact FRM| exact ZFC| exact OPC| exact NC| exact EW| ].
    intros RNG4 st4 m5 r4 q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 LE4 HA5 SO5 MI5 ST5 KP5.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA5, KP5.
    set (F4 := ((oids oP ++ oids oH) ++ oids oR) ++ oids oW) in *.
    (* -- the state *)
    pose proof (lbl_relA_rems F4 bl LBL LR) as LR4.
    assert (BS4 : bmapA (bremsA F4 bl) (lremsA F4 bl LBL) iS = Some kS)
      by (rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| exact AP5| exact LR]).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS4) as INS4.
    destruct (dc_factsC Lay RNGs RNG4 _ LO _ FK m m5 sp lo pv pd NS bz kv kS GEO SGN FIMG FSTK LE4 HA5 LOA LOS STOP INZ
                Z1 Z2 IKV KV1 KV2 INS4 ES SSZ KP5) as (FP4 & SFP4 & ZSV4 & _ & _ & KPV4 & _).
    unfold dc_jms. apply A_zallocA.implMDA_prefix.
    eapply (FSH RNG4 FR fc sp lo pv pd NS NS _ m5 ZF0 0 r4 gp (wz RATP_A) q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17
              q28 q29 q30 q31);
      [exact GEO| exact SGN| exact FP4| exact SFP4| exact ST5| exact MI5
      | exact (KPV4 _ _ ZFC ltac:(lia) ltac:(cbn; lia))| exact (KPV4 _ _ OPC ltac:(lia) ltac:(cbn; lia))| exact ZSV4
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia| ].
    apply evtF_done.
    subst NS. unfold HOOK_HDR_A in *.
    cbn [map].
    eapply (ZdEndA1W.ade_hfreeA AI RESV Lay RNG4 _ st4 LO _ FK m5);
      [exact HA5| rewrite ZdEndA4.d_blocks_sdA; exact LR4| rewrite ZdEndA4.d_blocks_sdA; exact BS4| exact MI5| exact ST5
      | exact LOA
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
      | clear - SP16; Z.div_mod_to_equations; lia
      | lia
      | rewrite unsigned_lit by lia; exact T5
      | rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RC5
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE4| exact FSTK|];
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
      | ].
    intros RNG5 st5 m6 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE5 HA6 SO6 MI6 ST6 KP6.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite ret_pc_even by lia.
    cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
    pose proof (ZdEndA5.apres_stepA AI LO iS (bremsA F4 bl) (lremsA F4 bl LBL) FK (sp - 192) m m5 m6 KP5 KP6) as KPF.
    assert (EF : ofrees oP oH oR oW iS = F4 ++ [iS]) by (unfold ofrees; subst F4; rewrite <- !app_assoc; reflexivity).
    assert (EB : bremsA (ofrees oP oH oR oW iS) bl = blk_remove iS (bremsA F4 bl))
      by (rewrite EF, bremsA_app, bremsA_one; reflexivity).
    assert (EL : lremsA (ofrees oP oH oR oW iS) bl LBL = lremA iS (bremsA F4 bl) (lremsA F4 bl LBL))
      by (rewrite EF, lremsA_app; reflexivity).
    unfold dc_wpostC. cbn [snd]. fold bl. rewrite EB, EL.
    split; [reflexivity|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE4 LE5)|].
    exists m6, (wz A_dcStmt.A_DC_RA_FS), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
    split; [reflexivity|].
    split; [exact HA6|].
    split; [rewrite SO6, SO5, SO4, SO3, SO2; reflexivity|].
    split; [exact MI6|]. split; [exact ST6|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA6 RT)|].
    exact KPF.
  Qed.

  (* ===================================================================== *)
  (** ** the tail *)

  Hypothesis FAILH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fail.
  Hypothesis FRETH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fret.

  Theorem fail_tailC : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd S : Z) (p0 : aptrA) (A0 szW szH szB : Z) (ow op oh ob : og) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (j0 pdj : list byte)
      (bz kv : ablk3) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    (* the model: the state granted, some array denied *)
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob)%bool = true ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 5 < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL -> 32 <= szW -> 32 <= szH -> 32 <= szB ->
    (* the frame and the call's geometry; free's unwinder traces;          's statics *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG5 sp pv pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG5 S (A0 + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    Forall (fun r => In [AFREE_PC; r] (al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    (* the source's z_stream in a block of the caller's arena: its two hook words and its footprint across the frees *)
    In kv LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    (* the state at pending_buf's zalloc return *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG5 ps0 ps5 LB LBL FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nl5A ow op oh ob p0 A0 szW szH szB) m m5 sp lo pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 5896)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 132)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 120))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0 + 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ow -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA op -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA oh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))]))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRun14A.dc_res14 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nb5A ow op oh ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) p0 szW szH szB ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_postA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A12_keepA.keep_def12A 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz (A0 + 32)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ob))
               y11 y12 y13 y14 y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 96))) (wz (A0 + 32 + 5888))
               (wz (A0 + 32 + 112)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (pv + 64))
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 112))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 HA z ds ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd S
      p0 A0 szW szH szB ow op oh ob c j0 pdj bz kv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL SZW SZH SZB GEO SGEO FP SFP LOA LOH LOS SPT FRM0 FSTK FIMG TRS HCI IZ Z1 Z2
      IKV KV1 KV2 MID AEF5 BF5 PDJ5 ZFC5 OPC5 ZSV5 NC5 CW CP CH.
    pose proof LOS as LOS0. unfold A_dcMidC.DC_STACK_C in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGEO as (NS0 & NS8 & NSR & NSS & NSI & NSV & NSD).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (pd + 112 <= lo \/ sp <= pd)) in PDS.
    change (id (pd + 112 <= pv \/ pv + 112 <= pd)) in PVD.
    change (id (A0 + 32 + A_dcStmt.DC_SIZE <= lo \/ sp <= A0 + 32)) in NSS.
    change (id (pv + 112 <= A0 + 32 \/ A0 + 32 + A_dcStmt.DC_SIZE <= pv)) in NSV.
    change (id (pd + 112 <= A0 + 32 \/ A0 + 32 + A_dcStmt.DC_SIZE <= pd)) in NSD.
    pose proof MID as (HP5 & SO5 & LE5 & MI5 & RT5 & ST5 & SZ5 & SHZ5 & KEEP5).
    set (n := d_alloc_n d) in *.
    set (NLl := ZdInitLibA.nl5A ow op oh ob p0 A0 szW szH szB) in *.
    set (NBl := ZdInitLibA.nb5A ow op oh ob n p0 szW szH szB) in *.
    set (LH0 := map to_ablock (NLl ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NLl ++ LB ++ LBL) -> In (to_ablock b) LH0)
      by (intros b Hb; unfold LH0; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ZdInitLibA.in_nl5A ow op oh ob p0 A0 szW szH szB) as (INS & INW & INP & INH & INB).
    fold NLl in INS, INW, INP, INH, INB.
    (* the copy's block *)
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 32 + 1 * 5968) HP5 (INL _ (in_or_app _ _ _ (or_introl INS))))
      as (KS & _ & TS & MSA & _ & _ & _).
    unfold ab3_addr, ab3_size in KS, TS, MSA. cbn [fst snd] in KS, TS, MSA.
    assert (IB : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X;
          lia).
    apply IB in KS.
    assert (OVR : forall (o : og) sz, 32 <= sz -> (forall p A b, o = Some (p, A, b) -> In (p, A, sz) NLl) ->
                    0 <= ZdInitLibA.ovalA o < 2^64).
    { intros [[[pb Ab] bb]|] sz S32 IN; cbn [ZdInitLibA.ovalA]; [| lia].
      destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pb, Ab, sz) HP5
                  (INL _ (in_or_app _ _ _ (or_introl (IN pb Ab bb eq_refl)))))
        as (K & _ & T & _).
      unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T. apply IB in K. lia. }
    pose proof (OVR ob szB SZB INB) as OVB. pose proof (OVR ow szW SZW INW) as OVW.
    pose proof (OVR op szW SZW INP) as OVP. pose proof (OVR oh szH SZH INH) as OVH.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    assert (ATS : ATOP <= sp) by lia.
    (* the copy's zero shadow *)
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 (p0, A0, 32 + 1 * 5968) (A0 + 32) 5968 HP5
                (INL _ (in_or_app _ _ _ (or_introl INS))) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                ltac:(clear - MSA; Z.div_mod_to_equations; lia) ltac:(reflexivity))   (* 5968 mod 8 = 0 (         , as the ASan twin: lia fails here on r2) *)
      as (_ & _ & _ & ZNS & _).
    (* ===== the model: the five frees, then Z_MEM_ERROR ===== *)
    rewrite B1, B2, B3, B4.
    rewrite (ZdInitLibA.frees5A ow op oh ob n szW szH szB).
    unfold A_dcRun14A.dc_res14. rewrite B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B1, B2, B3, B4, ANY.
    set (oP := ZdInitLibA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB) in *.
    set (oH := ZdInitLibA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH) in *.
    set (oR := ZdInitLibA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW) in *.
    set (oW := ZdInitLibA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW) in *.
    (* ===== from the memory after the failure store on: both entries of the walk, then the return ===== *)
    assert (TAIL : forall mF : mem,
              munch [(A0 + 32 + 16, A0 + 32 + 24)] m5 mF -> wmono psegs m5 mF -> mem_inv psegs mF ->
              rt_cellsA mF -> stk psegs mF lo (sp - 192) ->
              A_dcStmt.adcA_frame sp mF (C8 (wz (shadow_of (A0 + 32 + 5896)))) (C8 (wz (A0 + 32 + 5896)))
                (C8 (wz (shadow_of (A0 + 32 + 132)))) (C8 (wz (shadow_of (A0 + 32 + 80)))) (C8 (wz (A0 + 32 + 132)))
                (C8 (wz (A0 + 32 + 80))) (C8 (wz pv)) (C8 (wz (shadow_of (A0 + 32 + 120))))
                (C8 (wz (A0 + 32 + 120))) (C8 (wz S)) (C8 (wz pd))
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
              rw_cells psegs mF (A0 + 32) (dc_cells (dc_pbuf c (ZdInitLibA.ovalA ob))) ->
              forall (POSTM : _),
              POSTM = (fun ms0 : machine_state =>
                 implMDA RNG5
                   (bindD (RP (map ZF (ofrees oP oH oR oW (Z.to_N n))))
                          (fun _ => bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n)))
                                          (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (@None deflate_state, Z_MEM_ERROR)))
                      (sd_blocks d (NBl ++ d_blocks d)))
                   ps5
                   (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 16384
                      ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z
                      ds m)
                   ms0) ->
              (oval oP <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
                 POSTM (MS (mkR (wz A_dcStmt.A_DC_RA_FB) (wz (sp - 192)) gp (wz RATP_A) t0 t1 t2 (wz (A0 + 32)) (wz SHB) a0
                                (wz (oval oP)) a2 a3 a4 a5 a6 a7
                                (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (A0 + 32 + 96))) (wz (A0 + 32 + 5888))
                                (wz (A0 + 32 + 112)) (wz (shadow_of (pv + 80))) (wz (A0 + 32 + 16))
                                (wz (shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (shadow_of (A0 + 32 + 112)))
                                t3 t4 t5 t6) FR (wz A_FA_ZFREE) fc None mF (seg_rom psegs)))
              /\ (oval oP = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
                    POSTM (dc_jms A_dcStmt.A_DC_RA_FB sp pv (A0 + 32) r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17
                             z28 z29 z30 z31 FR fc mF))).
    { intros mF MUF WMF MIF RTF STF BFF NCF POSTM EPM.
      (* the store's interval: the copy's pending_buf *)
      assert (FWF : Forall (ZdHeapKitA.kiv NLl pd sp) [(A0 + 32 + 16, A0 + 32 + 24)]).
      { unfold ZdHeapKitA.kiv.
        apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
        apply Forall_nil. }
      assert (HPF : AHEAPa L RNG5 (psa_m ps5) LH0 mF).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 mF _ HP5 MUF WMF _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left.
        exists (to_ablock (p0, A0, 32 + 1 * 5968)).
        split; [apply INL; apply in_or_app; left; exact INS| cbn; lia]. }
      assert (HPF' : AHEAPa L RNG5 (psa_m ps5) (map to_ablock (LB ++ NLl ++ LBL) ++ FK) mF).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HPF).
        unfold LH0. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
      (* the source's hook words and dest's bytes at mF: the store is in the copy *)
      assert (DJ : forall X k, (X + k <= A0 + 32 \/ A0 + 32 + 5968 <= X) ->
                     disjoint_from [(A0 + 32 + 16, A0 + 32 + 24)] X k)
        by (intros X k HX; cbn [disjoint_from]; split; [lia| exact I]).
      assert (ZFCF : rw_cells psegs mF (pv + 72) [C8 (wz ZF0)]).
      { eapply rw_cells_transport; [exact ZFC5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSV. unfold id, A_dcStmt.DC_SIZE in NSV. lia. }
      assert (OPCF : rw_cells psegs mF (pv + 80) [C8 (wz 0)]).
      { eapply rw_cells_transport; [exact OPC5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSV. unfold id, A_dcStmt.DC_SIZE in NSV. lia. }
      assert (PDJF : rw_cells psegs mF pd [CB 112 pdj]).
      { eapply rw_cells_transport; [exact PDJ5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSD. unfold id, A_dcStmt.DC_SIZE in NSD. lia. }
      assert (INSL : In (p0, A0, 32 + 1 * 5968) (NLl ++ LBL)) by (apply in_or_app; left; exact INS).
      destruct (ZdInitLibA.oslots5A ow op oh ob n p0 A0 szW szH szB (d_blocks d) LBL AN0 AN1)
        as (OSB & OSH & OSP & OSW & OSS).
      fold NBl NLl oP oH oR oW in OSB, OSH, OSP, OSW, OSS.
      assert (NDN : List.NoDup (map fst (NBl ++ d_blocks d)))
        by exact (ZdInitLibA.nodup_nb5A ow op oh ob n p0 _ _ _ (d_blocks d) AN0 AN1 IDS).
      assert (NDF : List.NoDup (ofrees oP oH oR oW (Z.to_N n))).
      { unfold oP, oH, oR, oW. rewrite (ZdInitLibA.ofrees_nb5A ow op oh ob n p0). fold NBl.
        pose proof (ZdInitLibA.nodup_nb5A ow op oh ob n p0 szW szH szB [] AN0 AN1 (ArmSpecA.ids_ok_nil n)) as X.
        rewrite app_nil_r in X. exact X. }
      (* the footprint at the walk's start *)
      assert (FIMG5 : rng RNG5 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FIMG).
      assert (FSTK5 : rng RNG5 lo (al_top L - lo)) by exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK).
      (* the walk's two entries *)
      destruct (dc_owalkC L RNG5 (sd_blocks d (NBl ++ d_blocks d)) ps5 LB (NLl ++ LBL) FK mF sp lo pv pd (A0 + 32)
                  bz kv (p0, A0, 32 + 1 * 5968) (Z.to_N n) oP oH oR oW (dc_pbuf c (ZdInitLibA.ovalA ob))
                  (wz (shadow_of (A0 + 32 + 5896))) (wz (A0 + 32 + 5896)) (wz (shadow_of (A0 + 32 + 132)))
                  (wz (shadow_of (A0 + 32 + 80))) (wz (A0 + 32 + 132)) (wz (A0 + 32 + 80)) (wz pv) (wz S)
                  (wz pd) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp FR fc
                  GEO SGEO FIMG5 FSTK5 HPF'
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact (ZdInitLibA.lbl_rel_nb5A ow op oh ob n p0 A0 _ _ _ _ _ LREL))
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact NDN)
                  MIF STF RTF LOA LOS0 SPT TRS IZ Z1 Z2 IKV KV1 KV2
                  ltac:(unfold ab3_addr; cbn [fst snd]; reflexivity)
                  ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSS) ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSB)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSH) ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSP)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSW) NDF BFF ZFCF OPCF NCF
                  ltac:(unfold oH; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_hd]; exact CH)
                  ltac:(unfold oR; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_prv]; exact CP)
                  ltac:(unfold oW; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_win]; exact CW))
        as [T1 T2].
      (* ===== back at zfree(opaque, copy)'s return: the table and the block list as before the call ===== *)
      assert (CONT : forall (a : unit) (D5 : DS) (st5 : PStateA) (RNG6 : footprint) (ms5 : machine_state),
                dc_wpostC L RNG5 (sd_blocks d (NBl ++ d_blocks d)) ps5 LB (NLl ++ LBL) FK mF sp lo pv (A0 + 32)
                  (ofrees oP oH oR oW (Z.to_N n)) gp FR fc (a, D5) st5 RNG6 ms5 ->
                implMDA RNG6
                  ((fun _ : unit => bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n)))
                                          (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (@None deflate_state, Z_MEM_ERROR))) a D5)
                  st5
                  (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 16384
                     ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z
                     ds m)
                  ms5).
      { intros [] D5 st5 RNG6 ms5 (ED5 & LE6 & m6 & r1 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                    & u28 & u29 & u30 & u31 & EMS & HA6 & SO6 & MI6 & ST6 & RT6 & KP6).
        cbn [snd] in ED5. subst D5 ms5. cbv beta.
        rewrite ZdEndA4.d_blocks_sdA in HA6, KP6 |- *.
        unfold oP, oH, oR, oW in HA6, KP6 |- *.
        rewrite (ZdInitLibA.ofrees_nb5A ow op oh ob n p0) in HA6, KP6 |- *.
        fold NBl in HA6, KP6 |- *.
        destruct (ZdInitLibA.front_remsA NBl NLl (d_blocks d) LBL (ZdInitLibA.lbl_rel_nb5A0 ow op oh ob n p0 A0 _ _ _))
          as [EB EL].
        rewrite EL in HA6, KP6. rewrite EB, ZdEndA4.sd_blocks_sdA.
        apply A_zallocA.implMDA_modify_ret.
        (* the frame, dest's state word and its shadow after the frees *)
        pose proof (ZdEndA5.In_LO_heapA LB LBL FK bz IZ) as IZ6. pose proof (ZdEndA5.In_LO_heapA LB LBL FK kv IKV) as IV6.
        assert (BF6 : A_dcStmt.adcA_frame sp m6 (C8 (wz (shadow_of (A0 + 32 + 5896)))) (C8 (wz (A0 + 32 + 5896)))
                        (C8 (wz (shadow_of (A0 + 32 + 132)))) (C8 (wz (shadow_of (A0 + 32 + 80))))
                        (C8 (wz (A0 + 32 + 132))) (C8 (wz (A0 + 32 + 80))) (C8 (wz pv))
                        (C8 (wz (shadow_of (A0 + 32 + 120)))) (C8 (wz (A0 + 32 + 120))) (C8 (wz S))
                        (C8 (wz pd)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold A_dcStmt.adcA_frame in BFF |- *.
          eapply (ZdEndA2.rw_cells_pres_stkA AI); [exact KP6| exact BFF| lia| lia| cbn; lia]. }
        assert (PDJ6 : rw_cells psegs m6 pd [CB 112 pdj]).
        { eapply (ZdEndA2.rw_cells_pres_blkA AI); [exact KP6| exact PDJF| exact IZ6| ..];
            clear - Z1 Z2 PD0 PDR; unfold amem_rng, SHB, HIGHMEM_LO in PDR;
            destruct bz as [[pz Az] nz]; unfold ab3_addr, ab3_size in Z1, Z2; cbn in Z1, Z2 |- *; lia. }
        destruct (A_dcKit2C.dst_stateC m6 pd pdj PDJ6 PDI) as (dst0 & DS6).
        destruct (A_dcMidC.blk_rangeC AI L RNG6 _ _ m6 kv pv 112 HA6 IV6 KV1 KV2 ltac:(lia) PV8 ltac:(reflexivity))
          as (RSV6 & WSV6 & _ & _ & _ & _ & _ & SSV6).
        destruct (A_dcMidC.blk_rangeC AI L RNG6 _ _ m6 bz pd 112 HA6 IZ6 Z1 Z2 ltac:(lia) PD8 ltac:(reflexivity))
          as (RSD6 & WSD6 & _ & ZSD6 & _ & _ & _ & SSD6).
        change (112 / 8) with 14 in SSV6, SSD6.
        assert (FP6 : A_dcStmt.adcA_fp RNG6 sp pv pd).
        { destruct FP as (F1 & F2 & _).
          refine (conj _ (conj _ (conj RSV6 (conj SSV6 (conj RSD6 (conj SSD6 (conj WSV6 WSD6))))))).
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F1|].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F2|].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm.
            unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in GHL |- *. lia. }
        unfold dc_jms.
        eapply (FRETH RNG6 FR fc sp lo pv pd _ m6 dst0 (wz (shadow_of (A0 + 32 + 5896))) (wz (A0 + 32 + 5896))
                  (wz (shadow_of (A0 + 32 + 132))) (wz (shadow_of (A0 + 32 + 80))) (wz (A0 + 32 + 132))
                  (wz (A0 + 32 + 80)) (wz pv) (wz (shadow_of (A0 + 32 + 120))) (wz (A0 + 32 + 120))
                  (wz S) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact GEO| exact FP6| exact ST6| exact MI6| exact RT6| exact BF6| exact DS6| exact ZSD6| ].
        intros m7 b1 MU7 WM7 MI7 RT7 ST7 ZS7. cbv beta.
        (* ===== the post's facts at m7 ===== *)
        assert (HP7 : AHEAPa L RNG6 (psa_m st5) (map to_ablock (LB ++ LBL) ++ FK) m7).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 _ HA6 MU7 WM7 _).
          apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bz).
          split; [exact IZ6|].
          clear - Z1 Z2. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia. }
        assert (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
        { eapply (ZdHeapKitA.aef_cells_munchI _ m6 m7 _); [| exact MU7| exact WM7|].
          2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I;
               clear - HX PDI; lia. }
          eapply (ZdHeapKitA.aef_cells_presO AI _ _ mF m6 _); [| exact HCI| exact KP6].
          eapply (ZdHeapKitA.aef_cells_munchI _ m5 mF _); [exact AEF5| exact MUF| exact WMF|].
          intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I;
            clear - HX KS; lia. }
        assert (SZ7' : stk_shz0 psegs m7 sp 16384).
        { unfold stk_shz0 in *.
          assert (BF : forall x, SHB <= x < HIGHMEM_LO -> outside [(A0 + 32 + 16, A0 + 32 + 24)] x).
          { intros x Hx. pose proof NSR as NSR'. cbn [outside].
            unfold amem_rng, A_dcStmt.DC_SIZE, SHB, HIGHMEM_LO in NSR', Hx. split; [lia| exact I]. }
          pose proof (A_u32.shz0_munch psegs _ m5 mF (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia) BF SZ5 MUF) as SZF.
          assert (SZ6' : shz0 psegs m6 (sp - 16384) 16384).
          { eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZF|].
            intros a Ha.
            exact (proj1 (KP6 (shadow_of a)
                            ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
                            (ZdHeapKitA.shadow_client2A AI _ _ a ltac:(lia)))). }
          exact (A_u32.shz0_munch psegs [(pd + 56, pd + 64)] m6 m7 (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia)
                   ltac:(intros x Hx; pose proof PDR as PDR'; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in PDR', Hx;
                         split; [lia| exact I]) SZ6' MU7). }
        assert (KEEP7 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
                  ~ A_copyCS.copyX pd a ->
                  m7 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m7 (wa a) <> None)).
        { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
          assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
          destruct (KP6 a Ha (ZdHeapKitA.aclient_lower2A AI _ sp (sp - 192) a ltac:(lia) HC)) as [E6 W6].
          split; [| intros X; apply WM7, W6, WMF, W5, X].
          rewrite (ZdHeapKitA.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m6 m7 _ sp pd a HP5 ATS MU7
                     ltac:(unfold ZdHeapKitA.kiv; apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil])
                     Ha HC NP).
          rewrite E6.
          rewrite (ZdHeapKitA.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m5 mF _ sp pd a HP5 ATS MUF FWF
                     Ha HC NP).
          exact E5. }
        (* ===== copy_postA's None branch ===== *)
        unfold A_copyCS.copy_postA. cbv beta iota zeta.
        rewrite USP.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE5 LE6)|].
        do 14 eexists. exists FR, fc, m7, (@nil (N * (aptrA * Z))), (@nil ablk3).
        split; [reflexivity|].
        split; [exact FRM0|].
        split; [reflexivity|].
        split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; lia|].
        split; [intros b []|]. split; [constructor|]. split; [exact I|].
        split; [exact HP7|].
        split; [rewrite SO6; exact SO5|].
        split; [exact AEF7|].
        split; [exact MI7|]. split; [exact RT7|]. split; [exact ST7|]. split; [exact SZ7'|].
        split; [exact KEEP7|].
        split; [cbv [Z_MEM_ERROR]; lia|].
        split; [cbv [Z_MEM_ERROR Z_OK]; lia|].
        split; reflexivity. }
      subst POSTM. split.
      - intros NZ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        eapply (A_hookF.implMDA_bindD RNG5); [exact (T1 NZ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)| exact CONT].
      - intros Z0 r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31.
        eapply (A_hookF.implMDA_bindD RNG5);
          [exact (T2 Z0 r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31)| exact CONT]. }
    (* ===== the failure store, on to the first free ===== *)
    assert (EOP : oval oP = ZdInitLibA.ovalA ob) by (unfold oP; apply ZdInitLibA.oval_entA).
    apply A_zallocA.implMDA_prefix.
    eapply (FAILH RNG5 FR fc sp lo pv pd S (A0 + 32) _ m5 ZF0 0 (ZdInitLibA.ovalA ob) c
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              y1 gp (wz RATP_A) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
      [exact GEO| exact SGEO| exact FP| exact SFP| exact ST5| exact MI5| exact RT5| exact BF5| exact ZFC5| exact OPC5
      | exact ZSV5| exact NC5| exact ZNS
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia| exact OVB| rewrite CW; exact OVW| rewrite CP; exact OVP| rewrite CH; exact OVH
      | rewrite CW, CP, CH; exact (ZdInitLibA.nul_ofA ow op oh ob ANY)| | ].
    - intros NZ mF MUF WMF MIF RTF STF BFF NCF. apply evtF_done.
      destruct (TAIL mF MUF WMF MIF RTF STF BFF NCF _ eq_refl) as [X1 _].
      rewrite <- EOP in NZ |- *.
      (* BOTH (b2): the zfree entry of the both adcA_fail: a0 = opaque, a1 = B, a2 = zfree, a3 = the shadow of NS + 16 *)
      exact (X1 NZ y5 y6 y7 (wz 0) (wz ZF0) (wz (shadow_of (A0 + 32 + 16))) y14 y15 y16 y17 y28 y29 y30 y31).
    - intros Z0 mF a0 MUF WMF MIF RTF STF BFF NCF. apply evtF_done.
      destruct (TAIL mF MUF WMF MIF RTF STF BFF NCF _ eq_refl) as [_ X2].
      rewrite <- EOP in Z0.
      (* BOTH (b2): the NULL exit of the both adcA_fail: a0 = dest, a1 = 0, a2 free (the binder here named a0),
         a3 = the shadow of NS + 16 *)
      exact (X2 Z0 y1 y5 y6 y7 (wz pd) (wz 0) a0 (wz (shadow_of (A0 + 32 + 16))) y14 y15 y16 y17 y28 y29 y30 y31).
  Qed.
End FailTail.
