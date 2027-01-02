(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (           ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_minvA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_minvA.v (            unreplayed edition, md5
   ccbc14d7d7d74c6fbce970df6c401e87) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpX -> DU/Tr2/PSpX) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (         ): the two literals outside comments (addr-audit v3 over the mechanical port):
   - glob_shz_frame_armA's bound `0 <= a < <11-15 img_hi literal>` is now `< AddrAU.img_hi`: r2 AU ABase.AIMG_HI is defined
     as AddrAU.img_hi (           's ABase l.55), so the HI fact it unfolds gives it (the 11-15 text needed a literal because
     its AIMG_HI and img_hi differed);
   - warmA_disjoint_lowsh's 0x1000000 is a SIZE (the first 16 MiB of the low shadow, which holds the image's shadow on r2 too:
     AddrAU.img_hi >> 3 is far below it), not an address: kept, one                         row (    ).
   - the frame layout (r2 AU V = F + 480, ArmStmtA.A_V_OFF; 11-15 V = F + 32): vhullA_in_frame's frame bound 1024 -> 2048
     (a LEMMA STATEMENT change, the only one: with V at +480 the hull ends at most at F + 1184), with the new lemma
     fk_fsize_2048 (1128 <= fk_fsize c -> 2048 <= fk_fsize c) feeding it in vhull_presFA; fk_fsize_1024 kept as it was.
   Nothing else names an image value: every address is an AddrAU / DAUImg / ABase / ShadowA name.
   SPEED r1 (   ):                     's last bullet ran `cbn; lia` over [CB 4096 _] (7.4 s user); it now rewrites with the
   new lemma cb4096_sizeA (by reflexivity) before lia. Proof-only. *)
(* b6 DRAFT, UNBUILT: both twin of                  (template md5         ); made by                         *)
(*           (ASan arm kits, family (b), r6             over ArmStmtA r11: MemInvAo ends in       's [PenvA.penvA RNG m],
   which the close keeps ([penvA_m_frame_armA]: ashenv and the canary cells are image cells, stdout's clean buffer and the
   strings' shadow lie in the low shadow, apart from every piece; the footprint half is the same RNG); the closes take
   [actx_siteA] (an arm calls its sites with dsl_step's own fake frame among ac_fk); [penvA_rng_mono] carries the
   footprint half to a larger RNG; r5             over ArmStmtA r10, MemInvAc's last conjunct vhull_okA (V's
   hull), which the close keeps by wmono ([vhull_okA_mono]; no new premise); r4             LR_FRAME and GS_FRAME in the client-wise forms the allocator can
   meet (note sitegaps-0403 G2 / G3: bytes and writability of the representation's own addresses; the shadow of the
   interface's aci ranges), no global wmono; r2 DRAFT             over ArmStmtA r6, the invariant at the action's footprint
   RNG, which the close keeps; r1           ): the ASan twin of               closing MemInvAc after an
   arm ([minvc_close_armA]) and the action-boundary preservation [presFA F (winVA F)] ([presF_armA]), over an arm
   footprint [W] of the shape [warmA]: the stack below sp from ac_lo + 4096, that window's shadow, V, the stdout FILE and
   its buffer, and scratch payload intervals [S]. What differs from U:
   - the heap is the allocator interface (AHEAP AI); its frame rule AI_frame needs every piece in a client range: the
     stack above ATOP + 4096, V in target_run's fake frame or above sp, the FILE and its buffer in the interface's client
     list (Section hypotheses ACI_FILE / ACI_BUF; the instance's drv_img_ranges has both), the scratch payloads in their
     blocks, the stack shadow as the shadow of app ranges;
   - callees may poison and unpoison their stack frames, so the caller re-establishes stk_shz0 at the end (as stk and
     mem_inv); stk_shw follows from wmono;
   - the runtime cells (rt_cellsA), V's shadow and [glob_shzA] ride through: image cells, or shadow apart from every
     piece ([glob_shzA] by its frame hypothesis GS_FRAME);
   - the auxv stays clear of V by ArmStmtA r5's actx_okA (V below ac_ab).
   The opened invariant [MemInvAo] is MemInvAc's body with its witnesses as arguments ([MemInvAc_iff] checks the text). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_minvA () := KReplay.lz_vm "#$6PI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr28ArmStmtA8aclientA!t#s5winVAK!wk<1!x-82eq!xH49Datatypes6option00I45stdpp9bitvector;definitions2bv00!wW>N02C9!udZ3Lib3Mem2waC!uR8notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!wNd6DAUImg5psegsK!vkC2!u>88eq_ind_r!vH`5Frame7outside!yys:actx_siteA!}R<6modulo!{Dtac_sp!~p=add!vW`8RunConst4ATOP!u4w!v2u;ARM_STACK_A!#4zF1!uMwab!s|wfrC4!xY&5Lists4List2In!#4Y;4prod00!xs\4Spec8AsanCtrl4aptr!uOs6ac_buf!ysxbC<!s|h5AsanW5ABase6al_top!t~s4ac_L!t}v4ablk!s~v7al_fake!t%p;AFake_iface6FAKESZI!x0wblock00!}Zx!w3yb_addr!t%zsize!#A>9x00K!wH}1!t&ykind02!zX|8fk_fsiz!#?0s7A_V_OFF!#H+sA_V_SIZE!#8v<list!#F+-!sF82!z>v:AMALLOC_PC!tLB1!#5twl_U!w5j7LayoutA8amem_rng!x5s3V_!#M6s;atraces_ok!#M<82or!#M;:or!#?@]!#E5/7ATOP_lo!stohiC>!vJh2Sp7A_minvA6AMinvA:Transports=stk_sh_bounds!y`kShadowA3SHB!#IS<div!t>r9s!s-$_of!{yr:HIGHMEM_LO!#52sab3!#;b$!t#wsize!#3}u9in_ranges!t'p=AMalloc!#:E$3aci!v3j5RTlsA8RERRNO_A!u'j!|g-=warmA_!#TP%!#47;!#Y#\6Common7RunDraw:atop!wI%!|o<>pow_pos_nonneg!#5Z74True!#`x=:pow!sf&!#Ny'9micromega9SatDivModCZ_mod!sP&!sWJdiv!sW2!tT;7div_mod!#3R<mul!sC<=mod!u~$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w@=1!#9$_9LiaTuning9zify_don!z::eq!#;K3!#@,+:comparison!xy>7!sL%eI!xE5:ZM!s1';!s\%!u@$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#El<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!st13Op203K!usA!uSG3!v~<8B!sJ&C!z3@CZ!sT$Checker_sou!w[?bool!#JI>!sF$1!t@A=!t@0C!zK<4find!#9et;div8!#C:%K!tw@!}F0!xBE5Psatz06!sOK2!ve<3nat!sEC1!t5K4!zn>3Pol01!#nf=Z!#3p7!t685!sOK7!w<N!|{F!|4G7!}GI!t<F3!sIE5!#>l75False00!#Avu!#I0'_div!u`I5!#M6~!#M6&5S_win!#]NvAIMG_HIC!|0<fst!sC=s!#3]k!tc/3KLS!zIF6!#l569in_or_app!u+=appC=!w{{blkA!#G9%!#B3[DUA6ModelA5psa_m!#w]e@disjoint!#J<&!zu~!zu+B!#KV$!tI+!#jbl!tE-:lib_arenaA!xD|6sfa!#hbr!#Pu0:AI_aci_img!t4~9!t4&lo!#~f76!#~f$!y1~!y1+G!#Qa/_!#6w%hi!#8cD7!tm~!tm+D!tm7C!$-#?;bv_unsigned!$,hc;wa!ss,!#xyrpresFA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.

(* ===================================================================== *)
(** ** Lists, blocks and the shadow map                                   *)
(* ===================================================================== *)
Lemma nodup_app_neq : forall {B} (l1 l2 : list B) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros B l1 l2 x y ND Hx Hy E. subst y. induction l1 as [|a l1 IH]; [destruct Hx|].
  cbn in ND. inversion ND as [|b l' NI ND']; subst. destruct Hx as [<-|Hx]; [| apply IH; assumption].
  apply NI. apply in_or_app. right. exact Hy.
Qed.

(** r5: V's hull rides through any step that keeps writability, into a larger footprint *)
Lemma vhull_okA_mono : forall RNG RNG' (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG m v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG' m' v.
Proof.
  intros RNG RNG' m m' v (VW & VR) WM LE. unfold vhull_okA, shw in *. split.
  - eapply wr_at_transport; [exact VW| exact WM].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VR].
Qed.

(** r5: a fake frame that holds V (32 + 648 bytes) is at least 1024 bytes long, its size being a power of two *)
Lemma fk_fsize_1024 : forall c, 680 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
  1024 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 4 c) as [C|C].
  - change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in P. lia.
Qed.

(** RETARGET r1 (r2 AU frame layout): a fake frame that holds V at r2's offset (480 + 648 = 1128 bytes) is at least 2048
    bytes long (fk_fsize_1024 above stays true and unchanged) *)
Lemma fk_fsize_2048 : forall c, 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c ->
  2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 5 c) as [C|C].
  - change 2048 with (2 ^ 11). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in P. lia.
Qed.

(** r5: V's hull inside a frame at [fr] (32-aligned, V = fr + A_V_OFF) of at least 2048 bytes. RETARGET r1: the 11-15
    bound was 1024 for V = fr + 32; with r2's V = fr + 480 the hull ends at most at fr + 1184, so 1024 is too small and the
    bound is 2048, what fk_fsize_2048 gives for target_run's fake frame (actx_siteA: A_V_OFF + A_V_SIZE <= fk_fsize c) *)
Lemma vhullA_in_frame : forall fr fs, fr mod 32 = 0 -> 0 <= fr -> 2048 <= fs ->
  fr <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_lo (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_lo (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_hi (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) mod 64 = 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_lo (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) + 64 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_hi (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhullA_hi (fr + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF) <= fr + fs.
Proof.
  intros fr fs F32 F0 FS. unfold vhullA_lo, vhullA_hi, A_V_OFF, VSIZE. Z.div_mod_to_equations. lia.
Qed.

(** r5: each shadow byte of V's hull is the shadow of a hull address (the hull is 64-aligned) *)
Lemma vhull_shadow_byte : forall HL HH x, 0 <= HL -> HL mod 64 = 0 -> HH mod 64 = 0 -> HL + 64 <= HH ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of HL <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of HL + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz HL (HH - HL)) ->
  HL <= HL + 8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of HL) < HH /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (HL + 8 * (x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of HL)) = x.
Proof.
  intros HL HH x H0 HL64 HH64 HLH Hx.
  assert (HL8 : HL mod 8 = 0) by (clear - HL64; Z.div_mod_to_equations; lia).
  assert (NH : Z.of_nat (nshz HL (HH - HL)) = (HH - HL) / 8).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (assert (HL / 8 <= (HL + (HH - HL) - 1) / 8) by (apply Z.div_le_mono; lia); lia).
    clear - HL64 HH64 HLH H0. Z.div_mod_to_equations. lia. }
  rewrite NH in Hx. split.
  - clear - Hx HL64 HH64 HLH. Z.div_mod_to_equations. lia.
  - unfold shadow_of at 1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shr3_add by lia. unfold shadow_of. ring.
Qed.

Lemma shadow_of_div : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x = x / 8 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
Proof. intros x. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma div8_bounds : forall a, 8 * (a / 8) <= a < 8 * (a / 8) + 8.
Proof. intros a. pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.mod_pos_bound a 8 ltac:(lia)). lia. Qed.

Lemma nshz_val : forall P len, 0 <= P -> 0 < len -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma ablk3_eq_dec : forall x y : ablk3, {x = y} + {x <> y}.
Proof. intros x y. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr in *. repeat decide equality. Qed.

(** the arena blocks the library may depend on, and the three scratch blocks (U's lib_arena / scr_tail) *)
Definition lib_arenaA (LA : list ablk3) : list ablk3 := firstn (length LA - 3) LA.
Definition scr_tailA (LA : list ablk3) : list ablk3 := skipn (length LA - 3) LA.
Definition arena_blocks_ofA (d : DS) (LA : list ablk3) : Prop := map (fun b : ablk3 => fst (fst b)) LA = map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d).
Lemma lib_scr_tailA : forall LA, LA = lib_arenaA LA ++ scr_tailA LA.
Proof. intros LA. unfold lib_arenaA, scr_tailA. symmetry. apply firstn_skipn. Qed.

(** the scratch intervals lie in the payloads of the three scratch blocks *)
Definition scr_ivsA (LA : list ablk3) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tailA LA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.

(** the heap's block list in MemInvAc *)
Definition LBa (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (LA LBL : list ablk3) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock :=
  map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F.

(* ===================================================================== *)
(** ** The arm footprint                                                 *)
(* ===================================================================== *)
(** pieces ((lo, hi) intervals): the stack below sp from ac_lo + 4096, that window's shadow, V, the stdout FILE (232
    bytes), its buffer (1024), scratch payload intervals [S] *)
Definition warmA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (W : list (Z * Z)) (S : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z =>
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)
            \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096) <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F))
            \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE)
            \/ (fst iv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ snd iv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232)
            \/ (fst iv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ snd iv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024)
            \/ In iv S) W.

Lemma warmA_nil : forall F S, warmA F [] S.  Proof. intros. constructor. Qed.
Lemma warmA_app : forall F W1 W2 S, warmA F W1 S -> warmA F W2 S -> warmA F (W1 ++ W2) S.
Proof. intros. apply Forall_app. auto. Qed.
Lemma warmA_cons_stk : forall F l h W S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 <= l -> h <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_stksh : forall F l h W S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096) <= l -> h <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) -> warmA F W S ->
  warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_V : forall F l h W S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F <= l -> h <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_file : forall F W S, warmA F W S -> warmA F ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232) :: W) S.
Proof. intros. constructor; [right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_buf : forall F W S, warmA F W S -> warmA F ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024) :: W) S.
Proof. intros. constructor; [right; right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_scr : forall F iv W S, In iv S -> warmA F W S -> warmA F (iv :: W) S.
Proof. intros. constructor; [right; right; right; right; right; assumption| assumption]. Qed.
Lemma warmA_weakS : forall F W S S', warmA F W S -> incl S S' -> warmA F W S'.
Proof.
  intros F W S S' H I. eapply Forall_impl; [| exact H].
  intros iv [X|[X|[X|[X|[X|X]]]]]; [left| right; left| right; right; left| right; right; right; left
                                   | right; right; right; right; left| right; right; right; right; right; apply I]; exact X.
Qed.

Lemma warmA_disjoint : forall F W S A n, warmA F W S ->
  (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F <= A) ->
  (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) <= A) ->
  (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE <= A) ->
  (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= A) -> (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A n.
Proof.
  intros F W S A n WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. destruct (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmA_outside : forall F W S x, warmA F W S ->
  (x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F <= x) ->
  (x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) <= x) ->
  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE) ->
  ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x.
Proof.
  intros F W S x WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbn in F1. split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
Qed.

Section AMinvA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the library representation depends only on its blocks (LBL, the arena's library part), their shadow and dsl.c's
      statics *)
  (* r4 (note sitegaps-0403 G2): the frame keeps the bytes AND the writability of exactly the representation's own
     addresses, no global wmono: an allocator call keeps writability only on its client addresses *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  (** the image globals' shadow: only the shadow of the heap interface's client image ranges matters, and with it its
      writability (r4, note sitegaps-0403 G3: the allocator keeps exactly that) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** the stdout FILE and its buffer are client image ranges of the heap interface *)
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.

  (** MemInvAc's body, its witnesses as arguments *)
  Definition MemInvAo (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (LA LBL : list ablk3) (errv : word) : Prop :=
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) LA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.scratch_okA m d LA
      /\ AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m
      /\ librep m d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) LA LBL
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_buf F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_buf F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_buf F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.astdout_ptr_cells m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_ab F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE /\ glob_shzA m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m.

  Lemma MemInvAc_iff : forall F RNG d s m c,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI glob_shzA F RNG d s m c <-> exists LA LBL errv, MemInvAo F RNG d s m c LA LBL errv.
  Proof. intros. unfold MemInvAc, MemInvAo. reflexivity. Qed.

  (* ------------------------------------------------------------------ *)
  (** ** block facts from the heap interface                             *)
  (* ------------------------------------------------------------------ *)
  Lemma blkA_range : forall L RNG st F LA LBL m b, AHEAPa L RNG st (LBa F LA LBL) m -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
    ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b) /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Proof.
    intros L RNG st F LA LBL m [[p A] n] HP Hb.
    assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n)
                    (LBa F LA LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & _). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact ABK|]. lia.
  Qed.

  Lemma blkA_disjoint : forall L RNG st F LA LBL m b1 b2, AHEAPa L RNG st (LBa F LA LBL) m ->
    In b1 (LBa F LA LBL) -> In b2 (LBa F LA LBL) -> b1 <> b2 ->
    ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint; eassumption. Qed.

  (** a scratch block is apart from every other block of the list *)
  Lemma scr_neqA : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b (scr_tailA LA) ->
    In b' (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ lib_arenaA LA ++ LBL) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b <> b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (PERM : Permutation (LBa F LA LBL) (map to_ablock (scr_tailA LA) ++ (map to_ablock (ac_lb F ++ lib_arenaA LA ++ LBL) ++ ac_fk F))).
    { unfold LBa. rewrite (lib_scr_tailA LA) at 1. rewrite !map_app.
      set (x1 := map to_ablock (ac_lb F)). set (x2 := map to_ablock (lib_arenaA LA)). set (x3 := map to_ablock (scr_tailA LA)).
      set (x4 := map to_ablock LBL). set (x5 := ac_fk F).
      transitivity (((x1 ++ x2) ++ x3) ++ (x4 ++ x5)); [rewrite <- !app_assoc; reflexivity|].
      transitivity ((x3 ++ (x1 ++ x2)) ++ (x4 ++ x5)); [apply Permutation_app_tail; apply Permutation_app_comm|].
      rewrite <- !app_assoc. reflexivity. }
    pose proof (Permutation_NoDup PERM ND) as ND'.
    eapply nodup_app_neq; [exact ND'| apply in_map; exact Hb| exact Hb'].
  Qed.

  Lemma In_scr_tailA : forall b LA, In b (scr_tailA LA) -> In b LA.
  Proof. intros b LA H. rewrite (lib_scr_tailA LA). apply in_or_app. right. exact H. Qed.
  Lemma In_lib_arenaA : forall b LA, In b (lib_arenaA LA) -> In b LA.
  Proof. intros b LA H. rewrite (lib_scr_tailA LA). apply in_or_app. left. exact H. Qed.
  Lemma In_LBa_l : forall F LA LBL b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. left. apply in_map. assumption. Qed.
  Lemma In_LBa_fk : forall F LA LBL b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) -> In b (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. right. assumption. Qed.

  (** the standing facts about the scratch intervals *)
  Record scr_factsA (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (LA LBL : list ablk3) (S : list (Z * Z)) : Prop := mkScrFactsA {
    sfa_win : forall iv, In iv S -> ablk (fst iv) (snd iv) /\ fst iv <= snd iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP;
    sfa_blk : forall iv b', In iv S -> In b' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ lib_arenaA LA ++ LBL) ->
              snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b' <= fst iv;
    sfa_hdr : forall iv b', In iv S -> In b' LA -> 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b' -> snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b' + 16 <= fst iv;
    sfa_fk : forall iv b', In iv S -> In b' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) -> snd iv <= ab_addr b' \/ ab_addr b' + ab_size b' <= fst iv }.

  Lemma scr_factsA_of : forall L RNG st F LA LBL m S, AHEAPa L RNG st (LBa F LA LBL) m -> scr_ivsA LA S ->
    scr_factsA F LA LBL S.
  Proof.
    intros L RNG st F LA LBL m S HP SI.
    assert (INL : forall b, In b (scr_tailA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb. }
    constructor.
    - intros iv Hiv. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP (INL _ Hb)) as (R1 & R2 & R3).
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> to_ablock b').
      { eapply scr_neqA; [exact HP| exact Hb|]. apply in_or_app. left. apply in_map. exact Hb'. }
      assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)).
      { rewrite (lib_scr_tailA LA). apply in_app_or in Hb'. destruct Hb' as [X|X]; apply in_or_app; [left; exact X| right].
        apply in_app_or in X. rewrite <- app_assoc. apply in_or_app.
        destruct X as [X|X]; [left; exact X| right; apply in_or_app; right; exact X]. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE) as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - intros iv b' Hiv Hb' S16. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb').
      destruct (ablk3_eq_dec b b') as [<-|NE]; [lia|].
      assert (NE' : to_ablock b <> to_ablock b').
      { destruct b as [[p A] n], b' as [[p' A'] n']. unfold to_ablock. cbn. intros E. inversion E. subst. apply NE. reflexivity. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_l _ _ _ _ Hb'L) NE') as D.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - intros iv b' Hiv Hb'. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      assert (NE : to_ablock b <> b').
      { eapply scr_neqA; [exact HP| exact Hb|]. apply in_or_app. right. exact Hb'. }
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ (INL _ Hb)) (In_LBa_fk _ _ _ _ Hb') NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
  Qed.

  Lemma In_full_of_rest : forall F LA LBL b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ lib_arenaA LA ++ LBL) -> In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL).
  Proof.
    intros F LA LBL b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H| right].
    apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; apply In_lib_arenaA; exact H| right; exact H].
  Qed.

  Lemma arena_chain_blocks_ofA : forall m head (d : DS) LA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) LA -> arena_blocks_ofA d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_ofA. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (E1 & _ & _ & _ & _ & next & _ & CH'). subst b'. f_equal. exact (IH _ _ CH').
  Qed.

  Lemma cell_munchA : forall W m m' a w v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' a w v.
  Proof.
    intros W m m' a w v MU D A0 AW C. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in *. rewrite <- C.
    destruct w as [|w']; [reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn_ext.
    - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.u_zw_small by lia. lia.
    - intros x Hx. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.u_zw_small in Hx by lia. apply MU.
      eapply disjoint_outside; [exact D| lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports across an arm footprint                              *)
  (* ------------------------------------------------------------------ *)
  Section Transports.
    Variables (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (LA LBL : list ablk3) (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem).
    Hypothesis WA : warmA F W S.
    Hypothesis HP : AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (LBa F LA LBL) m.
    Hypothesis SI : scr_ivsA LA S.
    Hypothesis AOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F.
    Hypothesis MU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m'.
    Hypothesis WM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m'.
    Let SF : scr_factsA F LA LBL S := scr_factsA_of _ _ _ F LA LBL m S HP SI.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fr F) VLOC0) as VLOC;
      pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL; pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in ALS.
    (* the wrappers first: unfold exposes the constants inside them only after *)
    #[local] Ltac nums :=
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A in *;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_OFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A in *.

    (** the shadow-window bounds of the stack pieces against the shadow band *)
    Lemma stk_sh_bounds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP / 8 + 512 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F + 4096) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO.
    Proof.
      afacts. rewrite !shadow_of_div. pose proof (div8_bounds (ac_lo F + 4096)). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds (ac_sp F)). nums. lia.
    Qed.

    (** the S intervals: in a client window, below ATOP *)
    Lemma S_win : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (sfa_win _ _ _ _ SF iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    (** an image range clear of the FILE and its buffer: untouched *)
    Lemma warmA_disjoint_img : forall A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> 0 <= n ->
      (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= A) -> (A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= A) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| left; lia| left| left; lia| exact H4| exact H5|].
      - pose proof (div8_bounds ATOP). unfold SHB in *. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    (** V against a heap block of the list *)
    Lemma V_apart_blk : forall b, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b.
    Proof.
      intros b Hb. afacts. pose proof (blkA_range _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
      destruct VLOC as [(cf & INF & VSZ) | VST].
      - assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf))
          by (destruct b as [[p A] n]; discriminate).
        pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
        destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in D |- *. nums. lia.
      - nums. lia.
    Qed.

    (** a range inside a heap block of the caller / the library / the arena's library part: untouched *)
    Lemma warmA_disjoint_blk : forall b A n, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ lib_arenaA LA ++ LBL) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (In_full_of_rest _ _ _ _ Hb) as HbL.
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_blk _ _ _ _ SF iv b Hiv Hb); lia.
    Qed.

    (** the 16-byte header of an arena block: untouched *)
    Lemma warmA_disjoint_hdr : forall b, In b LA -> 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b) 16.
    Proof.
      intros b Hb B16. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (V_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; lia| | lia| | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_hdr _ _ _ _ SF iv b Hiv Hb B16); lia.
    Qed.

    (** the shadow of an app range below ATOP: untouched *)
    Lemma warmA_disjoint_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len)).
    Proof.
      intros P len H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2). rewrite nshz_val by lia.
      pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      eapply warmA_disjoint; [exact WA| left| left| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - right. unfold SHB. lia.
      - right. unfold SHB. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    (** V's shadow: untouched *)
    Lemma warmA_disjoint_Vsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE)).
    Proof.
      afacts. destruct VLOC as [(cf & INF & VSZ) | VST].
      - apply warmA_disjoint_shadow; [nums; lia| unfold A_V_SIZE; lia|].
        pose proof (FKA _ INF) as FK. cbn in FK. nums. lia.
      - pose proof stk_sh_bounds as (SB1 & SB2). rewrite nshz_val by (nums; lia).
        pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + A_V_SIZE - 1)).
        pose proof (div8_bounds (ac_sp F)).
        eapply warmA_disjoint; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
        + nums. lia.
        + assert (ac_sp F / 8 <= V_A F / 8) by (apply Z.div_le_mono; nums; lia). lia.
        + nums. lia.
        + right. nums. lia.
        + right. nums. lia.
        + intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    (** at or above the auxv bound: untouched (V below it) *)
    Lemma warmA_disjoint_above : forall A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_ab F <= A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A n.
    Proof.
      intros A n H1. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmA_disjoint; [exact WA| right; lia| right| right; lia| right; lia| right; lia|].
      - unfold HIGHMEM_LO in SB2. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in SW. lia.
    Qed.

    (** the image globals' shadow, and the shadow of a heap block's byte: untouched *)
    Lemma warmA_outside_shadow : forall a, 0 <= a -> a + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
    Proof.
      intros a H1 H2. eapply disjoint_outside; [apply (warmA_disjoint_shadow a 1); lia|].
      rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    (** r3: the shadow of the stack at/above sp is untouched (presFA's shadow clause, ArmStmtA r7) *)
    Lemma warmA_outside_shadow_hi : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F <= a -> a < 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
    Proof.
      intros a H1 H2. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP).
      assert (SPA : ac_sp F / 8 <= a / 8) by (apply Z.div_le_mono; lia).
      eapply warmA_outside; [exact WA| left| right| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB in *. lia.
      - lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold SHB. nums. lia.
    Qed.

    (* ---------------------------------------------------------------- *)
    (** the conjuncts of the invariant                                  *)
    (* ---------------------------------------------------------------- *)
    Lemma arena_chain_frame_armA : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m head ar LA' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        exact (warmA_disjoint_hdr (b', A, sz) (SUB _ (or_introl eq_refl)) ltac:(unfold ab3_size; cbn; lia)).
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma AHEAP_frame_armA : AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (LBa F LA LBL) m'.
    Proof.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [X|[X|[X|[X|[X|X]]]]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb.
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    Qed.

    Lemma librep_frame_armA : forall d ps, librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. afacts.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. right. exact Hb.
      - eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. left. exact Hb.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. eapply disjoint_outside; [eapply (warmA_disjoint_img a 1)| ]; lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). pose proof (blkA_range _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
        apply warmA_outside_shadow;
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frame_armA : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
      (* zlib 1.4,         in 11-15 ABase.AIMG_HI was not AddrA.img_hi; the bound the two uses below need is
         a + 1 <= ATOP, which either gives. RETARGET r1: on r2 AU ABase.AIMG_HI is AddrAU.img_hi itself *)
      assert (Ha : 0 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply warmA_outside_shadow; lia.
    Qed.

    Lemma rt_cells_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwt H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      #[local] Ltac clt H := eapply cell_munchA; [exact MU| apply warmA_disjoint_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwt S1| rwt S2]|]. split; [rwt U1|]. split; [rwt U2|].
      split; [split; [clt M1| split; [clt M2| split; [clt M3| clt M4]]]|]. split; [rwt L1| rwt L2].
    Qed.

    (** SPEED r1 (         ,    ): the size of the     extension cell, by conversion once (cbn over [CB 4096 _] cost 7.4 s) *)
    Lemma cb4096_sizeA : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4096 l]) = 4096.
    Proof. intros l. reflexivity. Qed.

    Lemma aef_cells_frame_armA : forall (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        rewrite cb4096_sizeA. apply warmA_disjoint_img; lia.
    Qed.

    Lemma astdout_ptr_cells_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.astdout_ptr_cells m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
    Qed.

    Lemma errno_frame_armA : forall errv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia]. Qed.

    Lemma rauxv_ok_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_ab F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_ab F).
    Proof.
      intros (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply warmA_disjoint_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply warmA_disjoint_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frame_armA : forall b A bs, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ lib_arenaA LA ++ LBL) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= A ->
      A + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply warmA_disjoint_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma shz0_V_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length. exact warmA_disjoint_Vsh.
    Qed.

    (** r6: a range in the low shadow's first 16 MiB (the image's shadow): untouched *)
    Lemma warmA_disjoint_lowsh : forall A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 0x1000000 -> 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2). pose proof (div8_bounds ATOP).
      eapply warmA_disjoint; [exact WA| left; nums; lia| left; nums; lia| | right; nums; lia| right; nums; lia|].
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + pose proof (FKA _ INF) as FK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    (** r6: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) ride through: ashenv's and the
        canary's cells are image cells clear of the FILE and its buffer; stdout's clean buffer and the strings' shadow
        lie in the image's shadow; the strings' bytes are image bytes; the windows' writability rides by wmono *)
    Lemma penvA_m_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply warmA_disjoint_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard];
          apply warmA_disjoint_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        apply warmA_disjoint_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply warmA_disjoint_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply warmA_disjoint_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    (** [presFA F (winVA F)]: the action boundary's preservation *)
    Lemma presF_armA_core : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.winVA F) m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#-<4p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%4!sE&:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2S1Ag004Dp,2rcp,2AIp,1Fg005]S1Bp,1FO1f1O5g0073g007NS1Cg007hg008Jg008mS1DQ1;!tA%EO1S1Fp,2m'g009KS1Gf2O1O1p,1mQ!s3'O3g00:OS1HQ1CQ!t>$:hS1Ig00;eS1J!sS/3g00=5S1KQ!t'%LO3O1S1MQ!sc'Q1IQ1J!tA$Q1Gf3O1O3Q!sM%pB1000p,2MU!su&g00=WS1NQ10f2Q!wT$>5S1Op,1Wf0O2i201zpB0120p,3AOKg00?@!v<&1FO2Q11!tE$0g00@[S1Pg00A;S1Q!vJ%!wW$!w/$RO2S1SQ13O3S1T!s]$2g00BQS1Ug00BnS1V!s~$!s[&!x45>!vI$1S1WO1S1X!s2%YO1S1Z!yA$D9S1[!tE%O2S1\!t2%Q1UQ!s='g00EOO2Q!tl'O2S1]!sM-!u'/!tE&g00FkS1^Q1^Q1<!tP%!s$&2g00GPS1_!ss,`!ss'!s:&Q15Q!zT&^!s%-!zQ,aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!v|+Q!vw$HfS1h!t$'!vo$i!vo&jQ!|P$J<S1kg00JSS1lQ1lg00K3Q10O2!s'$S1mg00L?!v++MVS1n!u5&3S1o!u5'Q!sH+Nlg00PFS1p!sM&!u^$q!t=%Q[S1r!w{$g00S3Q!sK,S1s!vp$sg00TNO2O3S1t!s[%UnS1uQ1kQ1u!~6$WJS1v!tR,wQ!sy,X`S1xf1O1!sr$!s0$g00Z;S1yf!tX&zO3!{<%i211bpB1121S1{!t9%[VS1|!v\$0!uP$kQ1ug00\0S1}g00]LS1~f0O1Q!vt'g00^hS20f0!|D%!tf+!y8%g00`JS21g00abS22O2S23Q!sU&!s4$4i221c!|?$2S25O2S26!tI%g00c;S27Q10!t6$c[S28!|F%d;S29Q!s4$!z9-!yA+!s/+7!yY1!s5+;!zU0!s$8g00eYS2:!tL$O3O3g00f9!ww/2;O3S2<!vF&!tv&!tc&29Q!sa+Q!sO%=!w$%gQg00hiS2>!zU&!v3%?!y_'!~#8!s%5!ub2^!sA1!|:%2@!s,%A!uJ'S2BO!uk@S2CQ!tg'O2S2D!~I,!t~2E!}h+!~4$j=Q!{V02FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TQ!#6W%4O2f0Q1TQ2!#5_$\Q2S!sB'8!sB%!s9%1Q1]Q2R!sB'<!sB%!s9%1Q1`Q2Q!sB'@!sB%!s9%1Q1gQ2P!sB'D!sB%!s9%1Q1jQ2O!sB'H!sB%!s9%1Q1oQ2N!sB'L!sB%!s9%1Q1qQ2M!sB'P!sB%!s9%1Q1tQ2L!sB'T!sB%!s9%1Q1{Q2K!sB'X!sB%!s9%1Q26Q2J!sB'\!sB$!s9&1Q2<Q2I!sB'`!sB%!s9%1Q2=Q2H!sB'd!sB%!s9%1Q2?Q2G!sB'h!sB%!s9%1Q2DQ2F!sB'l!sB%DQ2Fg00kYS2UQ26!#5X-!~x+O2S2VfA!|G$l3S2W!tu$V!yE$lM!#:W'!{YM!s%D^!s%:!sA>!s%5!|I&XO1S2Y!|4;Z!s1,[!sJ9!s$GS2\Q!#=Y'O2S2]g00m[!v9/!#=wA!s%V!uq=2ZO1S2^!u-E!s$B2S2_g00ni!#3C+1Ug010[S2`g011nS2a!uQ2;O1S2bO2S2cO!y$%WO1S2dO2S2eg012KS2f!#@#-Q1ZO2S2gO1S2hO2S2iQ12Q2f!#@8+1S2jg013dS2kO2S2l!#BY$2iQ2l!{5't!{5%!s9$2W!t~$!#=e/fwO2Q14fwQ1fO2O2Q1H!sH&!#5e&!sH,2EO2O2O1O2!sq$|Q1m!s%$!#<4$mf0Q!#>w,2!s?%2g015>S2nf0O1fx!sq%xQ1UQ!s9%g016WS2o!#;u$S2p!t1$2pB012!t7-u!s%$1Q1w!u9-x!sz4!s9%Q1y!su'q!uJ:!s[+!uJ'S2r!tF41g0180S2sg019M!#Iu+O2S2t!v5%H!vs'!~C8!#=B4!s;72AO1S2u!z4D!x_$v!ww-!|?8!t,2!tH2^Q!t7Kw!vX$!uT?!s{-!uZ;!#=6$!s$CS2x!uL-UQ2x!t=1!st$!#4^$y!s\/zO2S2{!tvD!#AP1!sz/!#>kC|!tg1|!t-$!tX$}O2S2~!yu%!{N&:lS30!sW03!#CC$:!zK$31!{B%!|S+!#E^-!u7,!}O'0!sn%0!}O$S32!sW&!{p2!{m+!sw$4f1Q!{Z%!{1,O2S33!sR$!{l4!t1+!{l+34!#Jz$fxQ2f!#Fp$O2O2i232a'!sx$3!u9'!#3h&xO2fu!}L-Q!|q3!#3_%2r!vI&!sM1y!sM%y!#4-<!sH+!tt,5!tK'zO2S36f0!s|3{!sZ%{!s|=|!sH%|!s|-7g01<BS38p,1Fp,1Wp,1Sf}p,2WAg01=bS39Q14f}Q2gO2!t>0}O2g01><S3:!#8C'1Q2]Q2_O2S3;g01?OS3<Q19Q1eO2S3=Q14Q13Q19O2S3>!st$3!sB$!s?'fO2!#L5$S3?!s/'@!sN'!s\$Ag01@7S3Bg01@SS3C!t,%f1O3pB0000i242Ha!w~$4S3DQ3AQ3B!si'!ym$E!#UV%B1!sI$Fg01A7S3G!#@|,RO2S3H!s\'!#S,+3I!s:'!sH$J!s4'SO2S3K!s~+!u-$LQ!ur&?O2S3MQ!ug,?!ug,@!ug,N!s/'O!u&&!uR&?!uR,!uL'P!uL1@O2S3Q!uL1Rg01AhS3S!#=&,2bO2S3T!s]'!#@3+!s8&!sF%U!s4'c!tj'!tg'VQ3GQ!#T$03W!st'!#DO'Q!v5,iO2S3X!sk1Yg01BYS3Z!tg4[!#ZZ&0Q2b!#U#$3\O1S3]!#US&!#?D+Ug01C:S3^Q2b!tx$S3_Q1P!sz4`O2!#Rx&S3ag01CWS3b!sM4c!wV&!s4%d!|i'3Q3`O2S3eQ14Q3`!sE$O2S3f!sx'gg01D>S3h!sx4iQ14!u=&2S3j!sx$!s7$3`!w6%3`!sB$!xn,kg01DeS3l!sr4mQ3\!v7'c!v7$!sZ'ng01EKS3o!sZ4p!sZ,3`!xZ-!sa+qg01F1S3rg01FMS3s!si4teS3uQ3tQ3Z!xd3v!wq,1R!wq&wO1S3x!s<'!sV+UQ3^Q1RQ2a!sk3yO2!y9$!tb,zQ3b!sL3{!|9'!s4$|Q11Q3X!s:$i!s:$O2S3}!sg'~Q3h!sg240!sS$!tt$2S4!#73$!s7%i!{`&i!wP142Q3l!sl33Q3w!vn'y!wJ/44Q3o!sT35!sT,1i!|&,!sZ+6Q3rQ3s!s]37eS48Q47!w8$!#4;/49Q!vz,Q!vz7!sU1:O2Q1S!vz-4;!vz$!sL1<Q!vo&K!v1$S!vo'4=!s\'>!vo$!s\1?Q!vd0S!vd&S!vd2@!vd$!sa1A!v6,4:!vd0B!vd$!sT1C!vd-S!#7,+!sZ+D!vd'!s]1EeS4FQ4Ef4g01G^S4Gg01H8S4Hg01H^S4I!yf'O2Q3|eS4JO1S4KQ4=f;Q!s3%LQ3}fBQ4GQ4HQ!sW%!~[%Q3deS4MO1S4NQ3ff3Q3BQ3AfIf0f1O2i251!#9s$5S4!#7o$QpB1!s5$PfJ!sw019!sw%>eS4QO1S4RQ3Nf6!sw&O!sw%!sr'S!sr$E!sr'TfPQ!s[%UQ3?p-!#B2$0Q2:g01I?S4VO1Q27Q4VO1g01IkS4WQ10g01JIS4XQ10f!xW$Yf1g01JgS4Z!#]o$4g01KES4[!#`/%1KcS4\g01LGS4]!s;'M2S4^g01MQS4_Q4_g01N1S4`g01NQS4aQ!sQ&Q4^Q!sG$Q!sB$O5S4b!sB;YS4c!tq%PDS4d!uG$8O2S4eg01PgS4fQ!s<&!#g^%2S4g!t~$QNS4hO7S4ig01QnS4j!t27f4O6O7Q1KQ4_O1Q4iO8g01RR!sR,`O2S4kg01S4f0f2Q!yO$SfS4lg01TFS4mO2Q1CQ!s6%ff!vb$Q4mO3dg01UR!tk$3f1O3O4S4ni264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x`$9i2:4__x!xn%:i2;4__p!sB%;S4o!x`,11Q12!yB%!t]$12f1f2!#=Q,129!s+$:!s+$;S4pf0Q14p+01b!#AH$4q!s3&!#Ca&UO4i2<7__arith!tm$<i2=7__sat54!s7$=i2>!s7&3!s7$>i2?2z!sT%?i2@!sC&1!s7$@i2A!s7&0!s7$A!sN'B2H!sf%Bi2C2H9!s2$Ci2D3H15!s3$DQ1!#EM+p+01XO2ei2E3H1!sT%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$H!st%i2I3H1!u;%Ii2J3H1!tO%Ji2K3H12!s3$Ki2L3H1!u4%Li2M3H1!u0%M!tp'N2H!tA%Ni2O2H!t@%Oi2P2H!t?%Pi2Q2H!u;%Qi2R2H!tD%R!s+$Bi2S2H!sz%Si2T!v=%4!sy%Ti2U!s7&!uZ%U!s+$!vT%@i2V!vk&!t{%V!s+$>!s+$=i2W1!ua%WO3Q!#I5'h!#7M$2jf}O2Q1N!yR$U!#91/2bO2S4rQ2!{o$s!sH$2f0f~!#45%0g01V1S4t!#72+!#LJ&!#Bg$4rO2S4u!#GX,Q14!#:N/4u!#6F%O2Q!#JV+3;Q3=Q3@Q3DQ3FQ3HQ3LQ3S!th3vQ3IQ!#Ev'4r!#Ev14wQ3MQ3OQ3PQ3RQ3TQ3VQ3WQ3Y!#<>/!sr%xQ!#E,+!tn11P!sR3y!#<6-z!#<6/!sG%{Q!#Db-4!#N|$Q4y!sE&|O2S4!#@2&4~!#<A/!sH$50Q!#DQ-!sg%2Q4y!#<A051!#<A/!sa%2!#Co+4r!#<A-53!#<A/!sT%4!sT-y!#<A455!#<A2!s]%6eS57Q56Q3[Q3aQ3cQ3gQ3iQ3kQ3mQ3nQ3pQ3qQ!#D]%vQ3zQ3{Q3~Q40Q42Q43Q44Q45Q46Q!#@o$49Q4;Q4<Q4>Q4?Q4@Q4AQ4BQ4CQ4DQ4FQ4EQ4KQ4=Q4LQ3}Q!#<[$IQ4MO1S58Q4}f4!#;o%P!#;o/59Q4PfQ!#;c$5:Q3Nf7!sO&W!sO1;Q4TfX!sO&<!#<4$!s%%!#6X&!s%128Q4Vg01WOS5=g01X;S5>!#:O$XdS5?!s1%YMS5@Q!s%7g01YlS5AO1O1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO2S5IQ!t-'ZK!s-%[4!s-&U!#;H%Q!tE$Q5GO2S5JO3!sX+\3S5!s[&\\S5L!u:$6Q2XO1O2S5M!s_'EO2S5N!s_'Q!sZ$Q!sE,CO2S5O!sE<BO2S5P!sE3!t;$!yN%Q!sP'@Q!uo$2S5RO3S5S!sR'!sG+AO2S5TO3O3S5UO3!s$'g01]ES5VO2Q2:Q4V!#vy$!#@f$Q4WQ10!s+7XQ10f7O2S5Wf7Q!#@i'S5Xf4!s5,f2!sP&5O2S5YO4f!sy+!sI%f3!sG&6O2S5ZO4O4Q!#AO%Q4\!#?J6Q!#A18Q!#A+8Q!#A#&^1S5[Q10!#Kj$5\Q!#@z+<O2S5]O4Q4hO7Q!#@h99O6S5^!#@k-!tl:\!#B[9^TS5_!u0TQ!u'%!xY%`g01_8S5aQ5\!t}&O6S5b!tb,!sp?!ud&!#qa%2S5cQ5ag01__S5d!vC%`BS5e!tD$`Q4eO3Q5]O3!t8'8!uqDa!uU\\O2S5f!wZ,2@O2S5g!tI&S5h!w];:O6S5i!w]E5h!u4D!tuF!}b$jQ4fQ!vP$!vq':O2S5k!sK&!#gQ4!#ue0S5lO2S5m!vw+!tga!tV-2XO2S5n!tV<1YO1S5o!tY/pO2S5qO3S5r!uL$c!tbm5g!tW'ZO2S5sO3!t0$n!xB+t!yfxc!y[$g!~+B;O6S5u!u^/!w'Fe!vx=!s%@!#xiDS5vO2S5w!vB%!u4+O8!s$1Q4kQ4npB212!#F|$!#G6$8!#L=$!#L5&X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x7!s4$\!#Ls$i2]4__p!#=e$]i2^4__p!t$%^!#=`A!#C0&f6O2f7O2Q3\g01`eS5x!#A>&y!#m&%4!#Y[%2bf2O2f8!#D8+!#j{&\!#8l$zf!|w${!s:&7O2S5|!s3$CQ1Uf7Q5lO2O2S5}!tJ$Uf:Q!{G%~!tP$!s:'!zN$60f;O2S6!#H'%f9f8O2f@!sM+8Q5vO2f9!#F~0!s+J!#Ou0X!s+$Y!s+$Z!s+$[!s+$\!#P;$!s+$]!s+$^!#PD'kQ1fO2Q2_Q4|Q4y!#}T,!#ev+!#]n'!#Nu,kQ4rf7fRf[fiflp+01]p+01af^OB!yB$<i2_!#LF%!#MK$_!#L@$!s+$?!#Li$!#Lu,!s8%!#Mc$!#NS$Hi2`3H2!#M'$`!vL%Q4r!vM$S62p+01`O2ei2a3H!zd&ai2b3H2!t>%bi2c3H2!#Nd$ci2d3H2!#P&$d!sy%i2e3H2!#O{$ei2f3H2!#O#$!#U;$E!s+$F!s+$G!t`%!s+$D!s+$I!s+$J!s+$K!s+$L!s+$!#P_%!s+$N!s+$O!s+$P!s+$Q!s+$!#PA%!s+$T!s+$!#Ow/!s+$!#Ol/!s+$!v^%SQ12Q62f~O2S63eQ63eQ12Q4sf~O2e!sI$WQ2jg01aBS6!#Nn+O1S65O6O3f0!#NjC!#N6:!#JM~!#JMC3Q3BQ4OQ4PQ!#_B,4SQ4TQ!#^v&!#3-528Q4VQ5=!#FT&!#Ew$DO2S66!s:'O!s/'P!s/'RQ5TO3S67!#F7$Q!#F20S68!#F58!#E@%!#Ea&3O2S69!#Ea54!sG&4O2S6:O4O4S6;!#EdY!#@@<6O6O7S6<!#@@~10Q!#=g$!#9A'S6=!t?D!#=#w4g!tV$e!tV+>!v7;7O6S6?O7S6@!tW+!#GX:!tW:!t#98O6S6A!tuBeg01bbS6B!#@M&!#Cx$xO2!s1'zO2!#C:'S6CO7O6!#=1P!#=%$!#<y$!#<O$!#<G$!#<??!#;H&2O2S6D!zZ%E!s:&!{0$F!#:P%5!#;3$6G!s=%H!s=+1ZO2f6O2S6I!#;3%5f4!#:z$S6JQ11f;Q14f5Q!$-s%!#=8&!#;,]!#:s32Q2xp+01bO2Q4qQ2_!#:p7!#:g,bfSf`p+01Tp+01XfUO<!vo$<!#6y,!#7,$!#:S:!#7o$!#8A$D!$'0,x!#ce%!#<X%X!um&O1!#7M$!#9V~!#9V+S!s+$!#9\LW!#8l~!#8l~!#8lW!#7o,!#7#D!#6Hf!#5sf!#4d[!#4IDQ!#4D2|O2S6K!s4'}O2O3S6L!#4J'M!#4J~!#4J+6EQ6FQ6HQ6IQ!#3O0~O2S6N!#3R||!#3R~!#3RM|!#3R3~!#3R~!#3Rj1l!x0%O2S6OQ1kQ6Of0p,1SO3S6Pg01cIf1f!sE$QQ!$>D,g01e3S6Rg01fNS6S!sl%f1O3S6TO2!sH%fkS6U!s@/Vg01gHS6WO!$?|'Q2kQ!sX&Q6V!$5=-!sJ%2Q6TQ6VO2O2S6X!#5R~!#5R~!#5RJ!#j3F!#GR3FO2S6Y!s:&!#G[-67O3S6ZO3O3S6[!#GJ%!si2NQ6[!#Gf3!#ft?5Yf3!#fd,6\!#Gd37Q5XO4O4f7!s_1Z!#gE/6]f2Q!#H'$!#H$C!#709!#ds[1RO2S6^Q!#dn16_!#[LIk!s`$!#7-$e!w=$^!$%e,b!z}$3S6`Q5nO3S6a!#dg~Q!#d\-1;O2S6b!#8N'cQ5^O7S6d!tGYg01h_S6e!tzO5i!#_~F!#^~O!$[$>S6fO2S6!#^g'7!tf<u!tfG!vZ+!sq%!#Je8<O6S6!#dJE6c!#Nw`!#h$-^Q1:O1S6iO2S6jQ5qO3S6k!vi$k!#f%l6bQ5sO3S6l!v'$j!y_+m!t'an!|y0S6n!{oxk!#RG1o!x/;=O6S6p!vP-!#Plg>O6S6q!#RcC6B!#j|+S6r!#C$0!#C-]Z!s+$[!s+$\!#C@4i2g4__p!#g#$gi2h4__p!#g#$hi2i4__p!#g#$i!#:,J3w!#C\'S6s!#fB%3!$@w'f7O2S6tf4!#fE65O2S6uf8!#>F$2WQ11f:Q12f3Q6!$Rp%1f;!s7$f6!#>K$f<O2Q!#fe$1Uf9!#RC%vf6!#f%'9!#fP%wf:O2S6!$Ba%f9!$Fr$6y!#f`'!th$zfB!t5%DQ14f8!#Rd${!#F%N!#F;N!#fnA!s+$g!s+$h!s+$i!#F_$!#B9'VO3S6|p+0!$T0%!s0$!#gB$12Q6|Q!#BI'!sP$}!s>%2kQ6|!sI&R!s1%2_Q4:!#GO7!$1y,6}!t-$f?fSfTfcp+01Wp+01[p+01_fXO!#FO$!#G^c!uU+LO3!t-$!uR+[!uG,L!$[&$!#Gr~!#Grei2j2SW!s2$ji2k3Hiv!|]$ki2l2!s2&lO;i2m2H!#pV$mi2n2H!$>e$n!#H5$n20010!s#$12!s/&!sF$Wf0O1!$iL2!$i9&!$hy%!$\w,!$htT!sb,!$ha$35!sg41Q2sQ2t!$^w$!$h#,2v!$h},!$em12x!sB-!$d912|!sB-!$c0,Q30!s?,!$bs?!$an$!$aJ'y!$aJ/!u2$!$aD+!vZBz!t?%z!vZW!sb,!$l=:!sH,!$na'!v{:y!v{5!wa,!v{5!sB,!v{5!sB,!v{2!s?+!v{Oz!v{<Q!$cg$!v{>!$ct'!v{4!s\?!$d0+!s\0!$e1&|O2S6~f0!sd:~!sd%~!sd+!sE$kQ1mf1!$rf,!s[,1!#Uz$@!s^$!s0$!$rd%1O1Q2o!%13$!so%!tO$p+01AO2S70f0!t#&3!t#84!t#%C!t#+C!t#&4!t#%4!t#'g01iCS71!uH$!so&g01iaS72Q1mp,2LAp,3LBLO3S73f5Q2U!tH&5!tH0!s9&73O!$LO$5!s9,2!t'/!sH$O3g01j>!%+l'p,3RNGg01kbp,1sO1p,1F!tJ-p,1mf6p,2HPf0O:!u^$!%4l$Q2nf6!$By$!s0&2of6O1O2S74!v0+16Q18!sB-Q12Q74!#UQ4!s}07!s}+7!sa%7!s}%5!s}77!s}+5!s}1!x$-GO2S7!zv$!t3,9!t3+9!so%9!#O0$!t05:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!sa,!ty-K!%,T$!sl0=!sl1>!s<%>!sl3g01ll!sn'N!sg'!s3$g01n@f?!s?0Q!z:1!yD%g0207!xn$!y2$!z<&7f?!z<,?!z<5?Q77O3f;!z<$!#ZU~!#ZU~!#ZU@Q4oQ!$TN+2!wR'c!wR%!xo&!s@%!s=%f^O!$$|$!#AnL!#I{$!#@9$J!#3V%Y!x0%h!$#6&!#A;|m!s+$!tR%!#ng~!#ng~!#ngu!#Lq+!#^q%!#^m2Yf1Q69O!$EW[!#Pn85O6!#m6L4gQ5cO3S78!#Xh+!#]sH!$:A4!$Cl$79O3S7:Q4fQ!s{,!#QaR;!#P\01f3Q!%#&$U!$^G$!#62$2!s6$!tJ,Q1Uf2f!$Sd,!#N%9;!#m+%!||$!}0$O2!}B&!s;/f^O!$3I$!}>^1U!}:$!v>/;!~_&Y!~_%Y!~_%!}Z~!}Zf!{#4!#ev$!zw,!yA@\!x{$9!#\n&!xy:!vM$3!vH,f!$7+$<O7!#8g~!#8g~!#8gB!~x7X!#om$2S7<!v|,!$/mVe!$/m/!~pG7:!#dL,!}e?!}J%!$a~$!%1U+Uf!~e-!}:&129f0!|p%!$<O$!|Y\1Q12!|Y$!#:r%!#GJ%hQ7;!|M~!|MiO6i2o2R!$FG$oi2p2R!#Kk$p!#T}Bi2q2R!#UQ$q!sR?!#VX$r3Hb!uU%ri2s2Hr!s_$si2t2Hb!s2$t!t?C!#MR$!sL%i2u1x!sQ112u!#Vi7!#RT=!#O;+!#RT:!sH,!#RTBzO!#RT3!#S9+!#RT4!sB,!#RT4!sB,!#RT1!s?+!#RTN{!#RT<!v@E!#Qw+!#YJ%7!uw<{!uw5!v\,!uw5!sB,!uw5!sB,!uw2!s?+!uwO|!uw:Q!#T%$!uwA}!t@%}!y9=!sH,!y97!t,B!#U9+!t,;!sH,!t,4!#VE&~O2S7=f0!t5<!#U>%!#4F%A!t;<!sN4!tA-!sQ$kQ1uf1!%_G,S7>!t;0!#W$%B!sk+BQ1z!t;=!sN/!%L%,!#PG+C!#PG$!tF$!%`g-S7?!tF0!#WG%E!sv+EQ!%K2$4O1Q1y!#WG$S7@!tY=!sa/!tY/!t3-5!sP%F!sP+F!t3&5!t3%5!t3%A!t3=!sa/!t3'Q7!%AS,xf7!sP%H!sP+H!t3&7!t3%7!#:a&!t09I!s^+I!t0+f_f9f5O2!#V#'1x!#V#&!s0'y!#V#'4t!#T+,!$vm'_!#U/0!#X:,Q1UQ3_!$vd,!%By/p+01Lp,2WAQ2U!tg&L!%Bz3!s<$!$wHE!$/B~!$/B~!$/B+!#JW,!s%1!$-T16YQ6ZO3S7B!$-s:7B!$-sQZ!$nJ-S7Cf2!$-s18!$o5/8O2S7Df8!sZ/EO4!$P9-!s~%W!sJ1Ff3Q5Y!$/:]!$-AJ6jQ5aQ!$,pd6cQ!$jSF!$+qQu!#QYF5cQ5kO3S7GQ4fQ!$+0E6h!s}A!so&!$+0/!$'h~!$'h'gQ5q!$f/$!$&P'!s}`!$'D$!$i1+!u;C!$&lZ6p!#KDGG!#W$Q!#Wm2sO3S7H!$%h&7I!$%dti2v4__x!sX%!#wQ$!$F40B012g!#49G!$%?'7!$%?+!~l$Jf5!%,p,7KQ11Q5zf9!#CD&f;Q!#XF$4f5O2S7L!$%?%S7MQ11f<Q12Q7Lf7!#:^&2Q2\!t$%NQ12Q6Gf:!s=%60!$%I$!tT$!%BV$S7OQ11fBQ14!tf$f9f:O2S7P!t/%QQ14f8Q6wO!$hr~B1!vz$!$%08!#iW%xf_!#ZB$0!#;&%!%jRR^!s%Q!$tr-!s$YS7R!u,&!wD&!s5,S7S!$&L&!%3{'!$&L/yf_O1!sU&!$&p'!ut$f?fSfUfnp+01bp+01fp+01jfWO!#R\$!#StL!#R>$!#Rh$I!#?&%fQ2g!#S`&!$%~~B!#Sf1!#S`LSO3!#@^~!#@^~!#@^f!s%/!$I'8!%3m$HO1S7TO1S7UO2S7V!sJ07TO2S7W!$i{,T!$id/!s~>@Q7UO1S7XO1S7Y!{A$!t$0Y!s7,J!s/'!%2A&7V!%3%2QQ5I!s:6PO3Q5S!%2\+!#BpP!#BL-:O2f6!%2I,4!sD0<O2f<!sD,!%2i$!sj4;O2!#Bi-!sX2!#C<35!sQ-3!so09O2S7Z!sf1!#CU~!#;y$!$Ck$bO2S7[!$J{?7Q1aO1S7\O1S7]O2O3Q6b!%0id!$@FC!tO'6i!#5q$^Q6BQ5`!#=l'_!%5#ZQ!%3|J!#Fq$!v7/5`Q5]O3Q7^!%3b~1!$My&!$G5+7!#rB;?O6S7a!#Gwr!t;:@O6S7b!#H:Gk!x0'aO2S7cO3S7d!#HE/S7e!#HH<!t0A[Q10Q7RO2S7f!$KW0!u-:AO6S7g!#HnF!tGAcQ4fQ7f!#HAf!vE&!s+%w!ym%!$e'%d!#Up$!#H_M7`!#Jtf!s+$7\O2S7h!#K#'7[!wv+i!t3f6jQ!%6N&7h!t$+j!#L+`b!$OS07k!}Ixk!#pUTd!ta+l!x3-!}A;!swE!%8k,!zfE!${?+7m!%774O!$O`pvi2w4__x!sX%wi2x5__x1!#m7$xi2y!s5$!#n~$yi2z!s5$!#e/$z!#MU_!s%/!#Ma'9!#Ma+<!$yx$!$Ow,f=Q14f;!%f0&!%7s'!s['2b!s[$=!$PT69!%6h%!#N?$!%va$Uf7f8O2!$PU+Q12Q7Rf7O2fC!#N9%f7Q7R!#Kh%UQ1UQ5vf?O2!~J$!%80&2\f=!sI'f?Q5p!%7|/?!$|;$@!#Ng'?Q13!$8x&f>f;O2!uM%1Uf>f?O!#n1+4f<f=O2S7n!sP%<O2!#NuW!#O5lw!s+$x!s+$y!s+$z!#OMAU!#Lc'y!#MA&!%u',O2S7pQ!#MS$3eQ4:Q3`Q2c!#M\,[!#MeD2jQ2h!#Mb&7fKfSfUfhfi!#Mj6!#LH$!#MjZ!w[$!#Mm%!%_^'!s6$O2!#M|~!#M|e!u2,L!u22L!u2$f2!$p@~!$p@~!$p@P!#4-8!#g|57O3S7qQ5VO2S7r!sH&7r!%8I,7sO3S7t!$og@!$o--7u!#gr33!$og&!se'6]f7!$oR%S7v!#gA~!#gA'!#=v%`Q5g!#GC,S7w!#GF|!%NP+7x!$n6$7y!#G-q!tS@j!#C'05i!#FOY!#FD$!so-uO7O7S7z!#C~Cx!#Bqfb!#gt4S7{!#F\fn!#eb%|!#jF/S7}!t'ag!#Cv1~!yyZ6>Q6hO7S80!sg+!%/fQpQ!%<<2!#B4o!#AK6B012h!#4=G!#AE'6Q1UQ6tf3!#gv,81!#@d+4O2S82f8O2S83!$+I,Cf3O2!#gL$!#@c&3O2f;O2O2S84Q5z!#@'%8!#@<$9O2S85!s:+1ZO2S86!s=%7!tZ&8!#h-$88!#@H%8f7O2fAO2S89Q11fC!#h%$!%=gR!#?}`!$j8;f!%>?+!#h0$4!s0$Q7oO2S8:Q7p!v6$oQ6WO2S8;!#f=3!#?_8!#i++!#f6{!%>s0f!u2'1f!%>s1!#?O~!#?O^!#?,~!#?,~!#?,e!#>K,!#=RD!#<ND!#;ZD!#9_f!#9#D!#8DD!#7oD!#7P_M!#7P~!#7P_81Q83Q!#6P$85Q87Q88Q!#5f0~!#5f~!#5fR|!#5f&!#5Y$!#5N~!#5N[|!#5N3~!#5N~!#5Nj6OQ6Pg021Tp!$i|3Sp,2SFf1f=f0f9O9Q2WQ!%?m%x!$ew/!s5%Q1y!s<&6T!#Ud'2!${,+2O3S8<Q1x!$fE&!sb'>!sb%!s<%!${x'!sU$=O2!$|;53O3S8>p+01P!w7+P!t7,!sE$!#W9$1!yX%8?Q1xf?!t/$!%P,~!%P,~!%P,V!s%/7s!#OZ=6:!%@C-!#O>'5Z!#sz-O4!$8T+!#P8&!#tA-2!#t,+8Q7EO4S8@!#sb~!#sb%!#sW>cO!y]$A!#sJ0S8B!#I9Y7`!$8]G!#d]E!%:4K!#k3D!#jHD!#ihD!#i;[6oQ!%xm/!#;nQhQ!%80~!$5B7!|8D!$5907J!%7H-S8CQ11Q6u!#K,$D!%7$$4!%6x'6vf:O2S8EQ6xQ!%6P$6z!#du$1fBQ!%6>~!%6>2!$4:5f!%620XO3S8Fp+025!#K3'5!#7;%d!#7;$d!$Jo$!#<_KdO1!#7/+!t-$G!s|$!%6$%sp+01gp+01kp+01of\O!#;&$!%6$lN!%6$$k!#8h'k!t_,N!%6$&S8H!%6'~!%6'2!#=4$!#=-Ln!zi$Sf0O1!#;m+?!wX%!#:d$8>!#:i~!#:i~!#:ie!#:l<6\!#9|-9!#cM,8I!#:v,7Cf9!s1'D!s1,Z!sX/!$/>H!#9@_u!#9@a!$$q$!#xr+!#9@~!#9@~!#9@%!$L,A!%J9$!#{''!#9j[4iQ6p!#9j~!s+$w!#9pV!#9s-8!#yK+9O2S8!$H-/Q!&1R$7Lf2O2Q!$GH$5~f;O2Q61Q!$G4$A!#O1$!$G'$!#^='9!#xu$!#9{~!#9{4w!#:%8!#9g%8G!#J+%xfd!#Nn$5!#9hKy!#:G$!s`,Q8F!#9b<!#OSR!#9b0!#9&~!#9&o!$oa,211000!s'$i2{1o!sQ${!sQ$k!s+$lO;!s:$Wi2|2F!u#%|i2}2NV!sF$}!s+$s!$q5G!$q[O!$qVE!$mS&|O!$mS3!$n9+!$mS4!sB,!$mS4!sB,!$mS1!s?+!$mSN}!$mS:!u4/}!u45!$m++!u45!sB,!u45!sB,!u42!s?+!u4O~!u48Q!$mC$!u4'~!u45!$n3+!u45!sB,!u45!sB,!u42!s?+!u45!tU&p!%EO&!tX0p!%Ee1!t^5!sH4!td4!sH4!tj1!sE3!tp1Q70f0!tp,B!tp8!%FV-!tp9!sH0!tp8!sH0!tp5!sE/!tp21|Q6OQ6!'I>$!%tn$Q2tO3S8K!si&!#G`'0O3S8Lp!$oU1!#Gc'!sE$M!t#%!#3A$!$qA,EO2S8Nf1!t8&!t'+!sv%G!sv+GQ!si'!t_,1!t_$!t\'Tp!$oG1!%u4$!t:-IO2S8O!$rX$6Of3!se0!uC'4!#I}$K!so+K!u@,4!{X%g0234p,!'=l&f5f1O4Q!#]I-5O3Q6R!sP$4Z!sP-6f2!sP%13!t@,6O3O2Q4tQ2gO!&gp02aQ2g!&VX$8PO2S8Q!$oK%4Q2gQ1UQ8Q!$p1>O!$p11O!sd$S8RQ!$p41O!#J2?S!tS,S!u2&!tT$!&hR'8P!$6g0S8T!#JhfZ!tF,U!&hv+!uo+1P!sF,V!#So-WQ3b!sA,X!&hd/8VO2S8YQ14Q8V!vZ&S8Z!sa'[Q3h!sa,\!&h^/8VO2!zX$V!&h^08]Q3l!s[,^!&h&+8P!&hX-8_Q3o!sN,`!sN-VQ2g!sN,a!&hL%!sQ+beS8cQ8b!#Msz8ZQ58Q3f!&gs$59Q4PQ!&g[,5;Q4TQ!&gC0!#Ec5!$2t4!$XX166Q!&DF/S8d!s[&!s/0!$X4+!$X6969!$2w35!$r{%!%{y35!%{PJ!#N'9xQ6?!#`Eb!%sS$!$-1'8e!#LxC!$/Ua!&^=32yO2Q!&]fj!$/L$!$NrK!#Mz9!$4Nn!$P]$vO2S8f!$L'S!sd&wO2S8!$v%+S8h!tq;6A!u3o6K!u$16MO7S8iQ5^!$vg$O6!#RtY!%~mB!ut&!#gt&S8j!x:-!$sR2!#R@]!$L_R1Q6F!%,,$2f3Q2CO2Q6uQ!&[w'7!$J>$5!#@y/v!sW%4f5!#A_+f;!#Dr/5O2Q6N!%uC$!sH$!#Q~&Q11f>Q14f6f8!#>n$4f7Q86!$JZQ!#R:B!$Ij;!#>E'dO3p+02;!#C%0!s6%4!s0$!#C%%Q!#D1,!sE0!#D1&_!&\h,!#RS'!#@&'dO3!$pb/;f[f^fyf|p+021fgf_O!#P9$!#RM$!&\lF!#zz/!s+$f!tc&0!$p`,c!s+$!&\2%!s+$!s>%!&[|~!&[|2!#{5X!&\0&8ReQ8ReO3!#B2/!$J>/OO!',,,8P!'+t$8k!s7$!sW$Pf0!#G,%0g026?S8lQ10Q2j!sI$2f0Q2k!sG'fGQ4sQ65O6S8mQ12Q4s!sD$S8nQ!s]&h!s]%Q2e!s~,fIQ8kQ64Q2gO1S8oO6S8p!sK%Q8!se$q!#Cu<8SQ!#CE'4vQ!'+}=8UQ8WQ8XQ8[Q8\Q8]Q8^Q8_Q8`Q8aQ!#@@%!#CoE4xQ4zQ4{Q4~Q50Q51Q52Q53Q54Q55Q!'&P%!#A0x4}!#A0%P!'&2$8rQ8Zf5!#A+&PQ5<Q3Nf8Q!'%r$_!'%r/8sQ4Tf`!'%r$8t!$MTY!$tK'!$t@'!#Ap+!$rq'!'$c'Q66Q!&~X-!#B#%u!#Av&!s//!#B#D!#ik,X!$N:-!#B#57!s624Q!&~I$!#B9[5^Q!$oB~!$oB&l!$oB54g!$oBi7xQ5iO7S8v!sgC!#C{~!#C{:Y!#C{P!$:VD!#CQP!#Ax<5u!sZ<iQ6h!#A/a6pQ!#@Z/!#A<F!vU%gQ5w!y'-!#lUy!$<1`11f7Q14f6!$fV2Q1Uf6!$KR%w!$fa+3!&wV46u!$#Q$xQ12f5!'%i$8yQ!&wO-:!&wO%Q6x!#BE/7!#AV&!#BE+@!#BE/!sG,~O2!$L_$!#BL3!$>%$f:!#BL&9!t@&vO!$f/^!$>6m!#Bq'n!#Bq$E!#Bq1!#]|'2E!#Bq6!sE/!#Bq+8YQ8V!#Bw,[!#C$<nO3Q8P!sg$f7fYfcfhp+01Dp+01G!#C9$qfi!&89&i2~!&x}%!zT%~!#@A,!#C7M!s+$a!u/&9!#@L%5vO2S8zO2ei303H30pB2130i313H29!s3$1i323H28!s3$2i333H!|#%3!&y&$a!s+$b!s+$!#D0~!#D0~!#D0&!vy%S!#CP%QQ8zO2S8{eQ8{e!s;,k!vM$43SB1pB2134i353SB2!s3$5Q2hQ8oO6O3Q8mQ8nQ8pQ8q!#k5%25!%SF8R!yi'1R!%SF+b!sX$4!sU$kQ1uQ1}Q1~!+:@$!y}'20f1O!+944!+8w$1!#jI$!t?7V!t?+V!t?,0!t603!t623!t6<4O1O2fn!s^&5!s^25O1O3S8|!'t7$!%Ub'Q8|O1S8}!zH$}Q1y!s7$O2!%:_>!#F:L!#Enj!#G&G!#`D~4}Q8rQ3f!#F398sQ4TQ!#Es6!#9aE!#F&<5J!#`Y%!#EV%~!#EM&!s/4!%;N17X!%;$'7V!sj09!t<'!s/K!#F]-!s$/!%Vl@!&^a-91!&^$%!$1V+F!$E@+!#ax'!%V_$O4!$mu~!$mu18A!$mu0!#E5C!#EWC!$l~t!%&U'92!$3X$!srW7!#`?0S93!#D/%!#Gw~!#GwTeQ5mO3S94!#GrI!w4Q!%UEB!tS%94!&`'6^Q17Q7]!%MP/95!%5p&5w!#cX'!we^!um,6q!wbG!$^b~!$^b+!#h#~!#h#$8!$t^1!#Jh@gQ6BQ!#gi,!tX;7a!#gfu!trO!&y}'O7Q7b!#N+&S9!#N/Z7g!tDG!#h8'!$<-\!t3?94!u~2!%@p8BO6S97!$<s6!#OLqv!#ORAB012ii364__p7pB0136i374__p!t8$37i384__p!t@$38!#=SV8CQ8D!#N\,Cf2O2S98f!#h1+7R!s:%9!#j5$Q8y!$=j%!#Om$5!#Om&!sk$fAQ!%7>&f6!s@$S9:Q95O2!#Nz%!s{+Q9:O2fB!s:%2Q1Uf<!$v8$!%7_+<!#l6$!s7$CQ10f<!%7N$!#P|-!%7R'!#P|+G!#P|/!sG,!#P|$H!#P|5JQ7n!ti+!tX%!u0$;f=O2fL!$?x`!#QCfv!#QI@!s+$ipB1136!s+$7!s+$8!$@V'N!wY%!#Gz+!uV%<!w`$S9!w9&!#R2'w!#R2$NO!#R20N!#Qk'N!#R26!sE/!#R2%12Q9=!&co'13Q9<!xL'!#IV/jO1O2S9>!%wR02Q9>Q6!'Lp&!$BNC!#Rz'!u5'!t1+fAfcfdfqp+01Mp+01Pp!'+v%2@p+02Dp+02HfzfrO!#P9$<!#O1,!#S+[!#MJ&9<p+02!%~o'2BQ9=!#MD$epB21!#S7%!#On$!#Og$!#Rt~!#Rt~!#RtE!v3'!xo0!xk$?p+01Z!vD'1ZQ1UQ9?Q2!$8}'e!#Q=8!sY/!#Q=&ei393FK!t\$39i3:2_HpB013:i3;4INFV!s4$;!$DBASi3<3cf!sS%<!$DI>2134!s+$5!#T`0!|,,1Q!tv+Q!|,&S9@f>Q39!#4|'!#Tu3w!sM%A!$='2!sK0!sr&B!$=-2!sK0~!sK%C!~//!sH0!~/%S9DO2S9EO2S9FQ2UQ9BQ9Ef0O3O3O1i3=2H!vg%=Q1HQ9@!{&'!us>|!us4!tZ&G!us%9AQ9F!s/$BQ9E!tB$CQ9D!tB&3O1!t>-G!t>?6OQ6PQ6QQ!'32>!#UU~!#UU~!#UU~!#UUC!#>};!#tY@!#Ti/H!#TE&!s/J!#Ti4!%h_C7Df5Q7ZO4!$^i-f2Q!$_E/91f9!'4%`!$rZKh!$rZ;2AO2O3Q5n!%f{ec!$`:H!sd:!#K+O92Q6h!#P5<93!$]S$!#Oj$!#S`_7c!$:o/!#SRCc!#Tvk5]!$:dk!'1Y$!%`&+9I!u>D!'0yC!&+^D!#Nb~6BQ7c!#NbciQ!#Mu>!$cp~!#My8pB0136!s+$7!#5YV!$w:08!$w:/Q8xQ!'Gb'98f<!#G[$99f=O2O2f>!#Mh19;!#GG&f;!#L~$<!s7-1Z!s7'!t>$;!#L~4:O2Q14f:!#L~,F!#L~/!sG,!#L~$GO!#L~4IQ14f;!#OV%!s`$!s4%fK!#Lyr!$f,gp!#Ly?!#Ls'H!#J@+fO3S9JO!#Ld0q!#JU$HO!#Ld0!$UE'2H!#Ld6!sE/!#Ld+!s{+!t8$KQ!t;'9J!#LQ3J!#LQ/!'r,2!#LZB!u''Q9K!#LT%kp!#xQ%1Jp+02:p+02>p+02Bftfl!%_V/!#LOi!uc+Z!t[%<!v1+<!tw,Z!'2#/!#Lc~!#Lc~!#Lc`8=p+01T!v='1TQ8!$DY$1S9LeQ9L!uV%ji3>4Hiv'pB013>i3?3!s3'!wZ$!#F|&!$j<'3@3HI!vp%@i3A3HI!vw%ApB012s!s+$k!$ivGl!#LS<i3B2N!sx$3Bi3C2H!#66$C!sX+1!s~9!$~g$!$fh;p!$c`$!$fk6!s[AA!s[6!$cz$!sX;C!sX0!#7=+!$]@,!+nh+1fO2S9MO!+o?@!sn$4f2!+o?5!sO$!#Qg2!+op,!&Rc&!tm+DQ2f!#|x$O2Q8Nf0!tm6!v5$4f3!+mQ'!tj>4!sR%4!tjL!sW,!tj4GQ2ff4!tj&!sc8!$M4+!sc4HQ2f!#}Y$Q!$dI$!sc4!$21+!sc4KQ2ff8!#~k$NQ10Q2f!&Tg$0Q1A!&[N&1O!&iN$!'F_$5!u~'3!sS&!t+$!s_+!&XY$!vz5!#;`'!vzF!#b4+!vz2!t`&Q2f!'+E$f6!t53!%sd+!t5$g026[f<!'&E~!'&E~!'&ELf`!uh$f`!v%,T!'&1S!%Kh1!vu-V!%rM~!%rM4!'&0~!'&0~!'&0y!&v02!&u~-!#KKO!#qJ93!'%uGg028WS9NQ!$`@'19O2S9OQ1DQ1dO1!'}P+9P!#L-,9P!#K=G!'%6'1f1Q32O2Q9M!#FH3!'$U%!zV+`O2f`fTO!#@m$!&Ir\fV!|M$!{J~!{JeO!&vK$n!#>1'!#6=:!#DP$f<!#6=5!s\>=!s\%=!s\2!#6q,=O1!&jU$!sf8!+}d$f?!sf+Q11Q!&l5%!&l2&!%FM$4f@!&l+'!t'+A!t'&7!,Ic'xf4O1f!${#$fCQ!&k'$flf5!$9^1f5O1Q7AO3g029:fE!&M5~!&M5~!&M5c!%}2?6:!$Uv-!$Ud'5Z!'mk+!$6B'uf2Q69!#`S~!#`S/!&eBM!'k5D!$5}s!+N-+!%{}a!so-uO!&dpg!#^1~!#^1+!#]g:mQ!'kp0!vi@\!$8t1Q!#]/y!&<LW!%iL;2Q13f8O!+J~~!+J~3!s+$g!#C[$i!%O#%ZO1Q1yfZ!#}_$!&<N%9R!#X<3R!#}gM!s}%fi!%A&%zp+01np+022p+026fU!%SfS!x+%!'=`-3f_!'Gq~!'Gq~!'Gq~!'Gq~!'Gq'!#e3D!#rm$!&7S'!&xT/q!&\bJ6\f2Q8@!%S%0!%fy/!#rg~!#rg16`!&ZQg!#4y@!$?:0S9S!&x6x!&V4>!&wVCd!tr0!#9dF9S!#9dd!tbAHQ!&wmN!%Uc\pQ!&Q;/!tcA:!vG1!#p<~!&O_Z!&ug$6D!&ug&!&uL0!';z&82Q8EQ12Q8wf:O2Q7OQ7QQ1!&4P&!'J@'!+^l~!+^l$!&txDZO1f!,>s%!&s&$Z!#:`&2C!s5,!#:d;S!#;R%!#;`'!#:u&!#:k>!%ToR!#:k4Uf_!'S>-!#<i+!#;#~!#;#c!#Ry%|!z/$!#h{$!%Ssm!%V-8!sF$4p+01Lf!#bE$O!+i&$Wi3D2N!t-$3D!'I?C3E3H!,V9$3E!sS'1!u%?3!#jL6!u%511!u%:!uI'!sFv!#dz&w!yE$0135!s+$4!uN?!#n<$F2A!yk$3Fi3G2A!yY$3Gi3H4VL!#C%$3Hi3I3VAB!sy$Ii3J3VIM!s3$J!w'EK2R!$<1$K!#n&Bi3L3UZ!$8@$L!sSEM3UZ2!sS$M!sSEN5VLOC!s5$3N!sUEO3FK!#p<$O!sSEP3FKR!sS$P!sSEQ3TOP!sS$Q!sSER3IN!w<%R!sSES4FR3!v/%S!sTET4AB4!$Pf$T!sTEU3A!xm&U!sSEV3ALS!sS$V!sSEW3ALO!sS$W!sSEX3A!uX&X!sS?212Wg02;3Q1DQ1>O1S9T!-3W&2g02;]f2!#HH-f1Q4QO1Q3!#na$!#d<j9Q!#c|EQ!#cw$9OQ9T!#E0+7S9U!#?H'9U!#>hBQ1!#p^$!#pG%!#u^,@O!${y-129f0f6f5O!+qr$<i3Y6__sat!#yi$Yi3Z!s6%!#z-$Z!s<%O2O6O2Q1Mp,2WM!-6e%f0O2i3[1X!wV$[O4i3\2HC!s4$!#?}$!#r-%g02<jp,!-9X-Q!-9S&p,1mp,2m'O6eo").
Qed.
  End Transports.

  (* ------------------------------------------------------------------ *)
  (** ** closing MemInvAc after an arm                                   *)
  (* ------------------------------------------------------------------ *)
  (** the caller re-establishes what the arm rewrote (V's cell record, the VM state, the scratch layer, the stdout FILE)
      and what callees may change (mem_inv, the stack, its shadow) *)
  Lemma minvc_close_armA : forall F RNG (d d' : DS) s s' m m' W S (c c' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.scratch_okA m' d' LA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) c' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_cfg F) d' c' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.MemInvAc librep hp AI glob_shzA F RNG d' s' m' c'.
  Proof.
    intros F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply arena_chain_frame_armA; try eassumption. intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { rewrite HEQ. fold (LBa F LA LBL). eapply AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply librep_frame_armA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by (eapply aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply bytes_at_blk_frame_armA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frame_armA; eassumption|].
    split; [eapply astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply rauxv_ok_frame_armA; eassumption|].
    split; [eapply rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frame_armA; eassumption|].
    split; [eapply glob_shz_frame_armA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** r6: the footprint half of penvA is a list of rng facts, so it carries to a larger footprint *)
  Lemma penvA_rng_mono : forall RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_rng RNG'.
  Proof.
    intros RNG RNG' LE (RB & STRS). split.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.rrng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RB].
    - eapply Forall_impl; [| exact STRS]. intros p H.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact H].
  Qed.

  (** [presFA F (winVA F)] from an arm footprint of the [warmA] shape *)
  Lemma presF_armA : forall F RNG s LA LBL m m' W S,
    AHEAPa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lb F ++ LA ++ LBL) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.winVA F) m m'.
  Proof. intros F RNG s LA LBL m m' W S HP AOK MU WM WA SI. fold (LBa F LA LBL) in HP. eapply presF_armA_core; eassumption. Qed.

  (** r5: V's hull rides through a step that keeps every client address (a destructor's [presFA F (fun _ => False)],
      kill_postA): the hull lies in target_run's fake frame, whose shadow aclientA's last clause keeps *)
  Lemma vhull_presFA : forall F RNG RNG' m m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.presFA AI F (fun _ => False) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.vhull_okA RNG' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A F).
  Proof.
    intros F RNG RNG' m m' AOK PF LE (VHW & VHR).
    split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FR0 : 0 <= ac_fr F).
    { pose proof (FKA _ INF) as FK. clear - FK.
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      lia. }
    pose proof (vhullA_in_frame (ac_fr F) _ FR32 FR0 FS) as (HL1 & HL64 & HH64 & HLH & HH1).
    fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
    set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
    unfold shw in *. destruct VHW as (W0 & W1 & WH). split; [exact W0|]. split; [exact W1|].
    intros i Hi.
    destruct (vhull_shadow_byte HL HH (shadow_of HL + i) ltac:(lia) HL64 HH64 HLH ltac:(lia)) as (RA & EX).
    assert (R64 : 0 <= shadow_of HL + i < 2 ^ 64) by lia.
    assert (CL : aclientA AI F (fun _ => False) (shadow_of HL + i)).
    { unfold aclientA. right; right; right; right. exists (HL + 8 * (shadow_of HL + i - shadow_of HL)).
      split.
      - right. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)).
        split; [exact INF|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia.
      - split; [cbv beta; intros []| symmetry; exact EX]. }
    destruct (PF _ R64 CL) as [_ WV]. apply WV. apply WH. exact Hi.
  Qed.
End AMinvA.
