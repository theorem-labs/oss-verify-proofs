(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin         , which is RED at l.93 over the original's contract (build s5k1 in my trial tree: `lia` cannot find
   a witness): [vhullA_in_frame] says V's hull lies inside a frame of at least 1024 bytes, which holds for
   V = fr + 32 and is FALSE for the original's V = fr + 480 (the hull ends at fr + 1152 or fr + 1184). Three
   changes, nothing else: NEW [fk_fsize_2048] (1128 <= size -> 2048 <= size); [vhullA_in_frame]'s premise is
   2048 <= fs; [vhull_presFA] passes it. [fk_fsize_1024] is kept as stated. 25 other moved texts call the two
   lemmas with 1024: each needs the same two-token change (the list is in my note of this edition).
   r3 (          ; r1          built and is kept beside as                      ; it widened [warmA] IN PLACE and
   so changed what 36 citers of presF_armA get): THE ARM FOOTPRINT OF THE INLINED ARMS, BESIDE THE ONE THAT WAS.
   In the original the arms' 13 locals lie in target_run's fake frame, [ac_fr + 32, ac_fr + 480), and the arms
   write them and their shadow bytes [shadow + 4, shadow + 60). The patched footprint [warmA] has no piece for
   either (those locals lay in dsl_step's own fake frame). So:
   - [warmA] KEEPS ITS MEANING (six pieces) and every lemma that names it keeps its STATEMENT: warmA_nil / _app /
     _cons_* / _weakS, warmA_disjoint, warmA_outside, V_apart_blk, minvc_close_armA, presF_armA (over [winVA F]);
   - NEW [warmLA]: the six pieces, the locals (one range with V) and the locals' shadow: the footprint of an arm
     that writes its locals. NEW warmLA_of (a footprint as it was is one), warmLA_nil / _app / _consA / _cons_stk /
     _cons_stksh / _cons_V / _cons_file / _cons_buf / _cons_scr / _cons_loc / _cons_locsh;
   - NEW [minvc_close_armLA] (the close, over warmLA) and [presF_armLA] (over [winArmA F], the contract's window);
   - both footprints are [warmGA loc] (false / true) and Section Transports is proved ONCE for any loc, through
     NEW [warmGA_disjoint] / [warmGA_outside] (third premise over the locals and V; a seventh, LAST, over the
     locals' shadow). Its lemmas keep their names and gain the implicit [loc], which a citer's warmA fact fixes;
   - NEW [VL_apart_blk]: a heap block is apart from the locals and V (the whole fake frame is another block);
   - THREE STATEMENTS OF THE SECTION CHANGE (no text outside this one cites them): [warmA_disjoint_shadow] and
     [warmA_outside_shadow] take ONE MORE PREMISE, LAST (the range is apart from the locals);
     [warmA_disjoint_lowsh]'s bound is the IMAGE's shadow (SHB + [a1115]), not the first 16 MiB (nothing says the
     fake frame lies above 128 MiB). NEW [warmA_outside_shadow0] is the old statement for a footprint as it was;
   - [warmA]'s BODY is now [warmGA false ..]: a text that unfolds it or inverts a warmA fact sees that (two do:
     A_fr_TD, A27_mutA). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_minvA () := KReplay.lz_vm "#$@-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`>t!sB<3addC99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib8RunConst4ATOP!uL,4Init5Logic2or00C;!t,T4D17b3DUA3Tr28ArmStmtA5ac_fr!sul8A_FK_LOC!sxl3V_A!ssl:actx_siteA!vz83and00!w=9eq!y_>6modulo!w]psp!zZ@2!sD=8positive!sKI3!u,p!u|n;ARM_STACK!xrn5ac_ab!}s=pow!vSG1C4!sh&5Lists4List2In!yS29Datatypes4prod00!~wV4Spec8AsanCtrl4apt!}gm6ac_buf!xpq!v|>subC<!t:a5AsanW5ABase6al_top!u5l4ac_L!too4ablk!swo7al_fake!szi;AFake_iface6FAKESZI!wepblock!#:Nr!vorb_addr!szssize!#9@9x00K!w+v1!s{rkind02!z#u8fk_fsize!y+l7A_V_OFF!#@VnV_SIZE!#7u<list00K!sFA2!ylo:AMALLOC_PC!tEB1!#4qpl_U!vxc7LayoutA8amem_rng!#>clatraces_okA!#HDY5Frame=disjoint_from!ugdShadowA9s!s-$_of!#Dk<of_nat!t@k4nshzK!#JY:1!#K`b7ATOP_lo!snihiC>!uma2Sp7A_minvA6AMinvA:Transports=stk_sh_bounds!w$k3SHB!#@q<div!|<k:HIGHMEM_LOC!x?78eq_ind_!#:[c!vc-;div8!vO'!u[<mul!t`85proj2!xB~ts:l!x?,!umm?warmGA_!~c'!uT86!w6%!tEn=!~}+_div!|bV6Common7RunDraw:atop_range!#Kg'9micromega9SatDivModCZ_div_nonneg!s,&!x\<>pow_pos!sN&!#@d74True!#S$=:pow!t6'!tgBmod!tgJ7div_mod!ws83no!#ZB<=mod!uI$!y_$!sMAneg!sM25!u'$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vc=!#7IZ9LiaTuning9zify_done!#8V8eq01!#@h;:comparison!x>>7!sL%eI!x;5:ZM!s1';!s\%!u:$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#Aj;3nat!sEC1!t5K4!sO67EnvRing3Pol01!#Zt?3!t6K5!sOK7!w<N!u\76VarMap1t!tj8!sD,2!sD@1I!sD?!y075Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#IK<uni!t\?4kind!vD8!t|35!sJF4K!uHL1!yl>5PExpr!z`F3Op2!x38!sp2!{q=!v>%!uvG3!sj<6option!yF8!sl37!uJI!v<F4!sIE!v8F5!yo<8B!u&&!sH6!||-CZ!sT$Checker_sou!zL?bool!#Pq>!sF$1!t@A=!t@0!sR6!}<&4f!|#5!#CY%False!{|8!wR6!{_7!#3u:3!xqF6!#L8;2C!#7X;fst!sC=snd!#Ev~s5S_win!#\=oAIMG_HI!szo3KLS!#JTn!#rW$SH_LO!s}x!ute!s}-8nshz_val!#V/_7outside!#AZ;;div_le_mono!u4n>!#Kq%!tM&!#4eD7!#?Y=N!#8=>bool!#]Zd!|</!u1%!#`6laclient!#r}mwinVA!#3{73and!#G^=!#:w&0I45stdpp9bitvector;definitions2bv!#rdW3Lib3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!vH]5DAImg5psegs!x2nb3!#kH$!sxpsize!#6/n9in!#S^$s!s|i=AMalloc!#j2$3aci!uvc5RTlsA8RERRNO_A!#WLnwarm!#3w'!#{@69in_or_app!#<g<appC=!#3Ql!#<g%blkA!#X?%!|cVDUA6ModelA5psa_m!#8__@!#gh'!vH'!#?N~B!w[%!tB+!#y_e!t>-:lib_arenaA!w{u6sfa!#wmk!|W1:AI_aci_img!t,w9!t,&lo!xJ~tsG!}#0_!#a[%!#jK~rtsE!tC70C!#:l?;bv_unsigned!#:s];wa!sm,!#8Uj6presF!#>Yl7winArmA!wK~tsD!wK7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.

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
Lemma vhull_okA_mono : forall RNG RNG' (m m' : mem) v,
  vhull_okA RNG m v -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
  vhull_okA RNG' m' v.
Proof.
  intros RNG RNG' m m' v (VW & VR) WM LE. unfold vhull_okA, shw in *. split.
  - eapply wr_at_transport; [exact VW| exact WM].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VR].
Qed.

(** r5: a fake frame that holds V (32 + 648 bytes) is at least 1024 bytes long, its size being a power of two *)
Lemma fk_fsize_1024 : forall c, 680 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c ->
  1024 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 4 c) as [C|C].
  - change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in P. lia.
Qed.

(** Orig/: in the original V = fr + 480 (ArmStmtA.A_V_OFF), so a frame that holds V (480 + 648 = 1128 bytes) is at
    least 2048 bytes long. [fk_fsize_1024] above stays as it is (it is still true, and callers name it) *)
Lemma fk_fsize_2048 : forall c, 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c ->
  2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 5 c) as [C|C].
  - change 2048 with (2 ^ 11). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in P. lia.
Qed.

(** r5: V's hull inside a frame at [fr] (32-aligned, V = fr + 32) of at least 1024 bytes *)
(** Orig/: V = fr + 480, so the hull ends at fr + 1152 or fr + 1184: the frame must be at least 2048 bytes (the
    premise was 1024 <= fs; with it the last conjunct is false at 480). A caller that passed `1024 <= fk_fsize c`
    from fk_fsize_1024 now passes `2048 <= fk_fsize c` from fk_fsize_2048 *)
Lemma vhullA_in_frame : forall fr fs, fr mod 32 = 0 -> 0 <= fr -> 2048 <= fs ->
  fr <= vhullA_lo (fr + A_V_OFF) /\ vhullA_lo (fr + A_V_OFF) mod 64 = 0 /\ vhullA_hi (fr + A_V_OFF) mod 64 = 0
  /\ vhullA_lo (fr + A_V_OFF) + 64 <= vhullA_hi (fr + A_V_OFF) /\ vhullA_hi (fr + A_V_OFF) <= fr + fs.
Proof.
  intros fr fs F32 F0 FS. unfold vhullA_lo, vhullA_hi, A_V_OFF, VSIZE. Z.div_mod_to_equations. lia.
Qed.

(** r5: each shadow byte of V's hull is the shadow of a hull address (the hull is 64-aligned) *)
Lemma vhull_shadow_byte : forall HL HH x, 0 <= HL -> HL mod 64 = 0 -> HH mod 64 = 0 -> HL + 64 <= HH ->
  shadow_of HL <= x < shadow_of HL + Z.of_nat (nshz HL (HH - HL)) ->
  HL <= HL + 8 * (x - shadow_of HL) < HH /\ shadow_of (HL + 8 * (x - shadow_of HL)) = x.
Proof.
  intros HL HH x H0 HL64 HH64 HLH Hx.
  assert (HL8 : HL mod 8 = 0) by (clear - HL64; Z.div_mod_to_equations; lia).
  assert (NH : Z.of_nat (nshz HL (HH - HL)) = (HH - HL) / 8).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (assert (HL / 8 <= (HL + (HH - HL) - 1) / 8) by (apply Z.div_le_mono; lia); lia).
    clear - HL64 HH64 HLH H0. Z.div_mod_to_equations. lia. }
  rewrite NH in Hx. split.
  - clear - Hx HL64 HH64 HLH. Z.div_mod_to_equations. lia.
  - unfold shadow_of at 1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowA.shr3_add by lia. unfold shadow_of. ring.
Qed.

Lemma shadow_of_div : forall x, shadow_of x = x / 8 + SHB.
Proof. intros x. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma div8_bounds : forall a, 8 * (a / 8) <= a < 8 * (a / 8) + 8.
Proof. intros a. pose proof (Z.div_mod a 8 ltac:(lia)). pose proof (Z.mod_pos_bound a 8 ltac:(lia)). lia. Qed.

Lemma nshz_val : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma ablk3_eq_dec : forall x y : ablk3, {x = y} + {x <> y}.
Proof. intros x y. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr in *. repeat decide equality. Qed.

(** the arena blocks the library may depend on, and the three scratch blocks (U's lib_arena / scr_tail) *)
Definition lib_arenaA (LA : list ablk3) : list ablk3 := firstn (length LA - 3) LA.
Definition scr_tailA (LA : list ablk3) : list ablk3 := skipn (length LA - 3) LA.
Definition arena_blocks_ofA (d : DS) (LA : list ablk3) : Prop := map (fun b : ablk3 => fst (fst b)) LA = map fst (d_arena d).
Lemma lib_scr_tailA : forall LA, LA = lib_arenaA LA ++ scr_tailA LA.
Proof. intros LA. unfold lib_arenaA, scr_tailA. symmetry. apply firstn_skipn. Qed.

(** the scratch intervals lie in the payloads of the three scratch blocks *)
Definition scr_ivsA (LA : list ablk3) (S : list (Z * Z)) : Prop :=
  forall iv, In iv S -> exists b, In b (scr_tailA LA) /\ ab3_addr b + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= ab3_addr b + ab3_size b.

(** the heap's block list in MemInvAc *)
Definition LBa (F : actxA) (LA LBL : list ablk3) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock :=
  map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F.

(* ===================================================================== *)
(** ** The arm footprint                                                 *)
(* ===================================================================== *)
(** pieces ((lo, hi) intervals): the stack below sp from ac_lo + 4096, that window's shadow, V, the stdout FILE (232
    bytes), its buffer (1024), scratch payload intervals [S] *)
(** Orig/ r3 (          ): TWO FOOTPRINTS OVER ONE BODY.
    - [warmA] is the footprint AS IT WAS: the six pieces above. Every lemma that names it keeps its statement, so a
      citer's text stands.
    - [warmLA] is the footprint of an INLINED ARM THAT WRITES ITS LOCALS: the six pieces, AND the arms' 13 locals in
      target_run's fake frame, [ac_fr + 32, ac_fr + 480) (one range with V, which follows them), AND the locals'
      shadow bytes [shadow + 4, shadow + 60) (scope starts and ends). V's own shadow stays outside both.
    Both are [warmGA loc] (loc = false / true). The transports of Section Transports are proved ONCE, for any [loc].
    Under way (A) the first piece, the stack below ac_sp F, holds target_run's own frame words *)
Definition A_FK_LSH_LO : Z := 4.    (** the locals' shadow: bytes 4 .. 59 of the fake frame's shadow *)
Definition A_FK_LSH_HI : Z := 60.
Definition warm_baseA (F : actxA) (S : list (Z * Z)) (iv : Z * Z) : Prop :=
  (ac_lo F + 4096 <= fst iv /\ snd iv <= ac_sp F)
  \/ (shadow_of (ac_lo F + 4096) <= fst iv /\ snd iv <= shadow_of (ac_sp F))
  \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
  \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232)
  \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)
  \/ In iv S.
Definition warm_bodyA (loc : bool) (F : actxA) (S : list (Z * Z)) (iv : Z * Z) : Prop :=
  if loc
  then warm_baseA F S iv
       \/ (ac_fr F + A_FK_LOC <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
       \/ (shadow_of (ac_fr F) + A_FK_LSH_LO <= fst iv /\ snd iv <= shadow_of (ac_fr F) + A_FK_LSH_HI)
  else warm_baseA F S iv.
Definition warmGA (loc : bool) (F : actxA) (W : list (Z * Z)) (S : list (Z * Z)) : Prop :=
  Forall (warm_bodyA loc F S) W.
Definition warmA (F : actxA) (W : list (Z * Z)) (S : list (Z * Z)) : Prop := warmGA false F W S.
Definition warmLA (F : actxA) (W : list (Z * Z)) (S : list (Z * Z)) : Prop := warmGA true F W S.

(** the footprint as it was: names, statements and proofs as before *)
Lemma warmA_nil : forall F S, warmA F [] S.  Proof. intros. constructor. Qed.
Lemma warmA_app : forall F W1 W2 S, warmA F W1 S -> warmA F W2 S -> warmA F (W1 ++ W2) S.
Proof. intros. unfold warmA, warmGA in *. apply Forall_app. auto. Qed.
Lemma warmA_cons_stk : forall F l h W S, ac_lo F + 4096 <= l -> h <= ac_sp F -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_stksh : forall F l h W S, shadow_of (ac_lo F + 4096) <= l -> h <= shadow_of (ac_sp F) -> warmA F W S ->
  warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_V : forall F l h W S, V_A F <= l -> h <= V_A F + A_V_SIZE -> warmA F W S -> warmA F ((l, h) :: W) S.
Proof. intros. constructor; [right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_file : forall F W S, warmA F W S -> warmA F ((RSTDOUT, RSTDOUT + 232) :: W) S.
Proof. intros. constructor; [right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_buf : forall F W S, warmA F W S -> warmA F ((RSTDOUT_BUF, RSTDOUT_BUF + 1024) :: W) S.
Proof. intros. constructor; [right; right; right; right; left; cbn; lia| assumption]. Qed.
Lemma warmA_cons_scr : forall F iv W S, In iv S -> warmA F W S -> warmA F (iv :: W) S.
Proof. intros. constructor; [right; right; right; right; right; assumption| assumption]. Qed.
Lemma warmA_weakS : forall F W S S', warmA F W S -> incl S S' -> warmA F W S'.
Proof.
  intros F W S S' H I. unfold warmA, warmGA in *. eapply Forall_impl; [| exact H].
  intros iv X. cbv beta iota delta [warm_bodyA warm_baseA] in X |- *.
  destruct X as [X|[X|[X|[X|[X|X]]]]]; [left| right; left| right; right; left| right; right; right; left
                                   | right; right; right; right; left| right; right; right; right; right; apply I]; exact X.
Qed.

(** Orig/ r3: the wider footprint of an arm that writes its locals. A footprint as it was is one *)
Lemma warmLA_of : forall F W S, warmA F W S -> warmLA F W S.
Proof.
  intros F W S H. unfold warmA, warmLA, warmGA in *. eapply Forall_impl; [| exact H].
  intros iv X. cbv beta iota delta [warm_bodyA] in X |- *. left. exact X.
Qed.
Lemma warmLA_nil : forall F S, warmLA F [] S.  Proof. intros. constructor. Qed.
Lemma warmLA_app : forall F W1 W2 S, warmLA F W1 S -> warmLA F W2 S -> warmLA F (W1 ++ W2) S.
Proof. intros. unfold warmLA, warmGA in *. apply Forall_app. auto. Qed.
(** one piece of the footprint as it was (built by warmA_cons_* over warmA_nil), then the rest *)
Lemma warmLA_consA : forall F iv W S, warmA F [iv] S -> warmLA F W S -> warmLA F (iv :: W) S.
Proof. intros F iv W S H1 H2. exact (warmLA_app F [iv] W S (warmLA_of F [iv] S H1) H2). Qed.
Lemma warmLA_cons_stk : forall F l h W S, ac_lo F + 4096 <= l -> h <= ac_sp F -> warmLA F W S -> warmLA F ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_stk; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_stksh : forall F l h W S, shadow_of (ac_lo F + 4096) <= l -> h <= shadow_of (ac_sp F) -> warmLA F W S ->
  warmLA F ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_stksh; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_V : forall F l h W S, V_A F <= l -> h <= V_A F + A_V_SIZE -> warmLA F W S -> warmLA F ((l, h) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_V; [assumption| assumption| apply warmA_nil]| assumption]. Qed.
Lemma warmLA_cons_file : forall F W S, warmLA F W S -> warmLA F ((RSTDOUT, RSTDOUT + 232) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_file; apply warmA_nil| assumption]. Qed.
Lemma warmLA_cons_buf : forall F W S, warmLA F W S -> warmLA F ((RSTDOUT_BUF, RSTDOUT_BUF + 1024) :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_buf; apply warmA_nil| assumption]. Qed.
Lemma warmLA_cons_scr : forall F iv W S, In iv S -> warmLA F W S -> warmLA F (iv :: W) S.
Proof. intros. apply warmLA_consA; [apply warmA_cons_scr; [assumption| apply warmA_nil]| assumption]. Qed.
(** a piece of the arms' locals (or of the locals and V), and a piece of the locals' shadow *)
Lemma warmLA_cons_loc : forall F l h W S, ac_fr F + A_FK_LOC <= l -> h <= V_A F + A_V_SIZE -> warmLA F W S ->
  warmLA F ((l, h) :: W) S.
Proof.
  intros F l h W S H1 H2 H3. constructor; [| exact H3].
  cbv beta iota delta [warm_bodyA]. right. left. cbn [fst snd]. lia.
Qed.
Lemma warmLA_cons_locsh : forall F l h W S, shadow_of (ac_fr F) + A_FK_LSH_LO <= l -> h <= shadow_of (ac_fr F) + A_FK_LSH_HI ->
  warmLA F W S -> warmLA F ((l, h) :: W) S.
Proof.
  intros F l h W S H1 H2 H3. constructor; [| exact H3].
  cbv beta iota delta [warm_bodyA]. right. right. cbn [fst snd]. lia.
Qed.

(** the footprint as it was: the two eliminations, statements as before *)
Lemma warmA_disjoint : forall F W S A n, warmA F W S ->
  (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) ->
  (A + n <= shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= A) ->
  (A + n <= V_A F \/ V_A F + A_V_SIZE <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) -> disjoint_from W A n.
Proof.
  intros F W S A n WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbv beta iota delta [warm_bodyA warm_baseA] in F1. cbn in F1.
  split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. destruct (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmA_outside : forall F W S x, warmA F W S ->
  (x < ac_lo F + 4096 \/ ac_sp F <= x) ->
  (x < shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= x) ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x.
Proof.
  intros F W S x WA H1 H2 H3 H4 H5 H6. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. cbv beta iota delta [warm_bodyA warm_baseA] in F1. cbn in F1.
  split; [| apply IH; exact F2].
  destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
Qed.

(** Orig/ r3: the two eliminations for EITHER footprint: the third premise is over the locals and V; a SEVENTH
    premise, LAST, is over the locals' shadow. Section Transports uses these two only *)
Lemma warmGA_disjoint : forall loc F W S A n, warmGA loc F W S ->
  (A + n <= ac_lo F + 4096 \/ ac_sp F <= A) ->
  (A + n <= shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= A) ->
  (A + n <= ac_fr F + A_FK_LOC \/ V_A F + A_V_SIZE <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) ->
  (forall iv, In iv S -> A + n <= fst iv \/ snd iv <= A) ->
  (A + n <= shadow_of (ac_fr F) + A_FK_LSH_LO \/ shadow_of (ac_fr F) + A_FK_LSH_HI <= A) -> disjoint_from W A n.
Proof.
  intros loc F W S A n WA H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. split; [| apply IH; exact F2].
  assert (V0 : ac_fr F + A_FK_LOC <= V_A F) by (unfold V_A, A_V_OFF, A_FK_LOC; lia).
  destruct loc; cbv beta iota delta [warm_bodyA warm_baseA] in F1; cbn in F1.
  - destruct F1 as [[F1|[F1|[F1|[F1|[F1|F1]]]]]|[F1|F1]]; try lia. destruct (H6 _ F1); cbn in *; lia.
  - destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. destruct (H6 _ F1); cbn in *; lia.
Qed.

Lemma warmGA_outside : forall loc F W S x, warmGA loc F W S ->
  (x < ac_lo F + 4096 \/ ac_sp F <= x) ->
  (x < shadow_of (ac_lo F + 4096) \/ shadow_of (ac_sp F) <= x) ->
  ~ (ac_fr F + A_FK_LOC <= x < V_A F + A_V_SIZE) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) ->
  (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) ->
  ~ (shadow_of (ac_fr F) + A_FK_LSH_LO <= x < shadow_of (ac_fr F) + A_FK_LSH_HI) -> outside W x.
Proof.
  intros loc F W S x WA H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WA as [|iv W' F1 F2]; subst. split; [| apply IH; exact F2].
  assert (V0 : ac_fr F + A_FK_LOC <= V_A F) by (unfold V_A, A_V_OFF, A_FK_LOC; lia).
  destruct loc; cbv beta iota delta [warm_bodyA warm_baseA] in F1; cbn in F1.
  - destruct F1 as [[F1|[F1|[F1|[F1|[F1|F1]]]]]|[F1|F1]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
  - destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H6 _ F1); cbn in *; lia.
Qed.

Section AMinvA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the library representation depends only on its blocks (LBL, the arena's library part), their shadow and dsl.c's
      statics *)
  (* r4 (note sitegaps-0403 G2): the frame keeps the bytes AND the writability of exactly the representation's own
     addresses, no global wmono: an allocator call keeps writability only on its client addresses *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** the image globals' shadow: only the shadow of the heap interface's client image ranges matters, and with it its
      writability (r4, note sitegaps-0403 G3: the allocator keeps exactly that) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** the stdout FILE and its buffer are client image ranges of the heap interface *)
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** MemInvAc's body, its witnesses as arguments *)
  Definition MemInvAo (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) : Prop :=
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      /\ vhull_okA RNG m (V_A F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA RNG m.

  Lemma MemInvAc_iff : forall F RNG d s m c,
    MemInvAc librep hp AI glob_shzA F RNG d s m c <-> exists LA LBL errv, MemInvAo F RNG d s m c LA LBL errv.
  Proof. intros. unfold MemInvAc, MemInvAo. reflexivity. Qed.

  (* ------------------------------------------------------------------ *)
  (** ** block facts from the heap interface                             *)
  (* ------------------------------------------------------------------ *)
  Lemma blkA_range : forall L RNG st F LA LBL m b, AHEAPa L RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros L RNG st F LA LBL m [[p A] n] HP Hb.
    assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                    (LBa F LA LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & _). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact ABK|]. lia.
  Qed.

  Lemma blkA_disjoint : forall L RNG st F LA LBL m b1 b2, AHEAPa L RNG st (LBa F LA LBL) m ->
    In b1 (LBa F LA LBL) -> In b2 (LBa F LA LBL) -> b1 <> b2 ->
    ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint; eassumption. Qed.

  (** a scratch block is apart from every other block of the list *)
  Lemma scr_neqA : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b (scr_tailA LA) ->
    In b' (map to_ablock (ac_lb F ++ lib_arenaA LA ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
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
  Lemma In_LBa_l : forall F LA LBL b, In b (ac_lb F ++ LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. left. apply in_map. assumption. Qed.
  Lemma In_LBa_fk : forall F LA LBL b, In b (ac_fk F) -> In b (LBa F LA LBL).
  Proof. intros. unfold LBa. apply in_or_app. right. assumption. Qed.

  (** the standing facts about the scratch intervals *)
  Record scr_factsA (F : actxA) (LA LBL : list ablk3) (S : list (Z * Z)) : Prop := mkScrFactsA {
    sfa_win : forall iv, In iv S -> ablk (fst iv) (snd iv) /\ fst iv <= snd iv /\ snd iv <= ATOP;
    sfa_blk : forall iv b', In iv S -> In b' (ac_lb F ++ lib_arenaA LA ++ LBL) ->
              snd iv <= ab3_addr b' \/ ab3_addr b' + ab3_size b' <= fst iv;
    sfa_hdr : forall iv b', In iv S -> In b' LA -> 16 <= ab3_size b' -> snd iv <= ab3_addr b' \/ ab3_addr b' + 16 <= fst iv;
    sfa_fk : forall iv b', In iv S -> In b' (ac_fk F) -> snd iv <= ab_addr b' \/ ab_addr b' + ab_size b' <= fst iv }.

  Lemma scr_factsA_of : forall L RNG st F LA LBL m S, AHEAPa L RNG st (LBa F LA LBL) m -> scr_ivsA LA S ->
    scr_factsA F LA LBL S.
  Proof.
    intros L RNG st F LA LBL m S HP SI.
    assert (INL : forall b, In b (scr_tailA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb. }
    constructor.
    - intros iv Hiv. destruct (SI iv Hiv) as (b & Hb & B1 & B2 & B3).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP (INL _ Hb)) as (R1 & R2 & R3).
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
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

  Lemma In_full_of_rest : forall F LA LBL b, In b (ac_lb F ++ lib_arenaA LA ++ LBL) -> In b (ac_lb F ++ LA ++ LBL).
  Proof.
    intros F LA LBL b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H| right].
    apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; apply In_lib_arenaA; exact H| right; exact H].
  Qed.

  Lemma arena_chain_blocks_ofA : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_ofA d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_ofA. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (E1 & _ & _ & _ & _ & next & _ & CH'). subst b'. f_equal. exact (IH _ _ CH').
  Qed.

  Lemma cell_munchA : forall W m m' a w v, munch W m m' -> disjoint_from W a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell psegs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell psegs m' a w v.
  Proof.
    intros W m m' a w v MU D A0 AW C. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell in *. rewrite <- C.
    destruct w as [|w']; [reflexivity|].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.rdn_ext.
    - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.u_zw_small by lia. lia.
    - intros x Hx. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr.u_zw_small in Hx by lia. apply MU.
      eapply disjoint_outside; [exact D| lia].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** transports across an arm footprint                              *)
  (* ------------------------------------------------------------------ *)
  Section Transports.
    (** Orig/ r3: [loc] says which footprint: false, as it was ([warmA]); true, with the arms' locals ([warmLA]).
        It is implicit: a citer's [warmA F W S] fixes it *)
    Context {loc : bool}.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
      (LA LBL : list ablk3) (m m' : mem).
    Hypothesis WA : warmGA loc F W S.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis SI : scr_ivsA LA S.
    Hypothesis AOK : actx_siteA F.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.
    Let SF : scr_factsA F LA LBL S := scr_factsA_of _ _ _ F LA LBL m S HP SI.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC;
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH; unfold ARM_STACK_A in ALS;
      (* Orig/ r1: the fake frame's block and its client window, for the locals' piece [ac_fr F + 32, V + 648) *)
      pose proof VLOC0 as (cf0 & INF0 & VSZ0); pose proof (FKA _ INF0) as FKB0;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKB0.
    (* the wrappers first: unfold exposes the constants inside them only after *)
    #[local] Ltac nums :=
      unfold amem_rng, ablk, V_A in *;
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_V_OFF, A_V_SIZE, ARM_STACK_A,
        A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI in *.
    (** Orig/ r1: the locals' shadow against the shadow band: it is the shadow of [ac_fr F + 32, ac_fr F + 480),
        inside the fake frame's client window *)
    Lemma lsh_bounds : shadow_of (ac_fr F) = ac_fr F / 8 + SHB /\ 8 * (ac_fr F / 8) = ac_fr F.
    Proof.
      afacts. split; [apply shadow_of_div|]. clear - FR32. Z.div_mod_to_equations. lia.
    Qed.

    (** the shadow-window bounds of the stack pieces against the shadow band *)
    Lemma stk_sh_bounds : SHB + ATOP / 8 + 512 <= shadow_of (ac_lo F + 4096) /\ shadow_of (ac_sp F) <= HIGHMEM_LO.
    Proof.
      afacts. rewrite !shadow_of_div. pose proof (div8_bounds (ac_lo F + 4096)). pose proof (div8_bounds ATOP).
      pose proof (div8_bounds (ac_sp F)). nums. lia.
    Qed.

    (** the S intervals: in a client window, below ATOP *)
    Lemma S_win : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
      /\ fst iv <= snd iv.
    Proof. intros iv Hiv. destruct (sfa_win _ _ _ _ SF iv Hiv) as (X1 & X2 & X3). unfold ablk in X1. unfold HIGHMEM_LO. lia. Qed.

    (** an image range clear of the FILE and its buffer: untouched *)
    Lemma warmA_disjoint_img : forall A n, AddrA.img_lo <= A -> A + n <= AddrA.img_hi -> 0 <= n ->
      (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3 H4 H5. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmGA_disjoint; [exact WA| left; lia| left| left; nums; lia| exact H4| exact H5| |].
      - pose proof (div8_bounds ATOP). unfold SHB in *. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** V against a heap block of the list *)
    (** Orig/ r1: the locals and V, [ac_fr F + 32, V + 648), against a heap block: the whole fake frame is another
        block of the heap's list *)
    Lemma VL_apart_blk : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b + ab3_size b <= ac_fr F + A_FK_LOC \/ V_A F + A_V_SIZE <= ab3_addr b.
    Proof.
      intros b Hb. afacts. pose proof (blkA_range _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
      assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf0) (ac_fr F)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0))
        by (destruct b as [[p A] n]; discriminate).
      pose proof (blkA_disjoint _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF0) NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in D |- *. nums. lia.
    Qed.

    (** Orig/ r2: [V_apart_blk] AS IT WAS STATED (V alone), for its citers: a corollary of the lemma above *)
    Lemma V_apart_blk : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b.
    Proof. intros b Hb. pose proof (VL_apart_blk b Hb) as VB. unfold V_A, A_V_OFF, A_FK_LOC in *. lia. Qed.

    (** a range inside a heap block of the caller / the library / the arena's library part: untouched *)
    Lemma warmA_disjoint_blk : forall b A n, In b (ac_lb F ++ lib_arenaA LA ++ LBL) ->
      ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (In_full_of_rest _ _ _ _ Hb) as HbL.
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (VL_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmGA_disjoint; [exact WA| left; lia| | lia| | | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_blk _ _ _ _ SF iv b Hiv Hb); lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** the 16-byte header of an arena block: untouched *)
    Lemma warmA_disjoint_hdr : forall b, In b LA -> 16 <= ab3_size b -> disjoint_from W (ab3_addr b) 16.
    Proof.
      intros b Hb B16. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). pose proof (VL_apart_blk b HbL) as VB.
      pose proof (div8_bounds ATOP).
      eapply warmGA_disjoint; [exact WA| left; lia| | lia| | | |].
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - intros iv Hiv. destruct (sfa_hdr _ _ _ _ SF iv b Hiv Hb B16); lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** the shadow of an app range below ATOP: untouched *)
    (** Orig/ r1: ONE MORE PREMISE, LAST: the range is apart from the arms' locals [ac_fr F + 32, V_A F) (their
        shadow is a piece of the footprint now) *)
    Lemma warmA_disjoint_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= ATOP ->
      (P + len <= ac_fr F + A_FK_LOC \/ V_A F <= P) ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#+I,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10Q10g000NS11g000jS12f1O2S13g001HS14Q!s8'5Q!sJ$1dS16f3f2O2g002AS17p,2rcO1!s7$3FS18Q11Q16f4f3O2Q16g003`S19p,1FO1g004oO2S1:O2!sy%6AS1;!sC%f4O2O2p,3AOKg007N!t&$!sB$2g008bS1<g009=S1=!u2%9WS1>g00:7S1?!t0+;FS1@g00;dS1AQ!s%-g00<IS1BO1O1S1CO1S1DO1S1EO1S1FO1S1GO2S1HQ12O3S1IQ1<!uD%Q!u^+Q1@Q!s{1!s%'!sf$JO1!t'%KO1S1L!s2%MO1S1N!u:$<nS1O!tw%O2S1P!t0-O!u6+>=O2Q!uF'O2S1Q!sM'!uZ,?RS1R!sH,S!sH'R!sH+@a!tz'!uf&TQ!v4$A>S1UQ!s%,!sG,VO1S1WO1S1X!s7%YO2S1ZO2S1[!t-$=Q10Q1>Q!x<'Q!vN%\!vN&]Q!wf$AcS1^g00B:S1_Q1_g00BZQ10O2!s'$g00C`!tt+E0!u;&3S1`!u;%g00F?S1a!ue+!t5$g00F\g00GoS1b!sZ&!uq$c!tD%I=S1d!wk$g00JNQ!sK,S1e!w#$eg00KbO!ty$f!s[%M;S1gQ1^Q1gf0g00NPS1h!t_'Q!sv,O_S1if1O!wp%!s0$g00Q3S1jf!tU$O3pB1000i201bpB1120S1k!t3%RGS1l!vX$0!uW$^Q1gg00RaS1mg00T6S1nf0O1Q!|3-UKS1of0!tU%!t`-1!|`%VfS1pg00X7S1qO2S1rQ!sU&2O2S1si211cpB0121S1tO2S1u!tI%g00YIS1vQ10!t6$YiS1w!|Z%ZIS1xQ!s4$!u\$!{N2!yC+!s//AQ!ya0!|[$y!{i%!s$=!t%1!sl+!zC&zO1S1{!s2%|!sW$2g00[`S1}!u'$O3O3g00\@!xP0~O3S2!v}+!uU%!uB'xQ!sa+Q!sO%1!w_%]QQ!#4%&Q!ve$22!|U'!~C;!s%5!u|2!s;%zO1S23O1S24!ul'S25O!v5@S26!t]+O2S27!~z-!tt18!~E+!v:$^bQ!{x029O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2Gg00`7S2Hp,1Wg00aBS2If7!yM$bTS2Jg00c4S2Kf7f6O2O1O3f0Q1IQ2G!u0$PQ2FQ!sd%Q2If;O1Q2JQ2Kf;f:!sU,!sL$1<Q1QQ2E!sU-?!sU+?f>!sU,!sL$1<Q1SQ2D!sU-C!sU+CfB!sU,!sL$1<Q1[Q2C!sU-G!sU+GfF!sU,!sL$1<Q1]Q2B!sU-K!sU+KfJ!sU,!sL$1<Q1`Q2A!sU-O!sU+OfN!sU,!sL$1<Q1cQ2@!sU-S!sU+SfR!sU,!sL$1<Q1fQ2?!sU-W!sU+WfV!sU,!sL$1<Q1kQ2>!sU-[!sU+[fZ!sU,!sL$1<Q1uQ2=!sU-_!sU+_f^!sU,!sL$1<Q20Q2<!sU-c!sU+cfb!sU+!sL%1<Q21Q2;!sU-g!sU+gff!sU,!sL$1<Q22Q2:!sU-k!sU+kfj!sU,!sL$1<Q27Q29!sU-o!sU+ofn!sU,7Q29g00dAS2LQ1u!#<7-!#6q'O2S2MfAO3Q18!ud$M!|i$d[!#>5'!~sP!s%AU!s%:!sA>!s%5!#6,$2NO1S2O!#3X:P!s1,Q!sJ9!s$GS2R!#A7+O2S2Sg00ec!v9/!#AUD!s%S!uq=2PO1S2T!u-E!s$AS2UO2S2VfD!y'$!#=8$t!ye-w!ye+wfv!{q,0Q1sQ!#=^&Q1mQ1n!#>X$!#AK'of1O!#=O5r!s@'2!t3-{!t3+{fz!t3,!t&-3!t&23!t&<4O1O2fQ!s^&5!s^25O1O3S2Wf1O2!#@i&Q1iQ2WO1S2XQ16Q2XQ1j!s7$O2O3g00fk!#9{,6g00hVS2Yg00ibS2Z!xe2DO1S2[O2S2\O2!s8$K!yE%]Q2I!#Fa-Q1NO2S2^O1S2_O2S2`Q11!sJ$!#Fr&1S2ag00j?S2bO2S2cO2!~O$`Q2c!v[,p+01B!v^'!s3$p+01A!~X,`Q2cg00kRS2d!#@e&aQ2ZQ1aQ16p+01Ep+01D!t}&B!wb%[O2Q2Z!sD$!s3$S2e!sG010!tQ1FO1f0O3i221zpB0122g00l0S2f!sj$O1!vb%g00mGS2gQ2[Q2eO2S2h!sF%2Q14!t<%16Q2h!tB$O2O2Q2f!tw,F!sR+!tV'S2i!t%'Q!s|&ZQ2i!se&S2jQ2i!t&$Q2i!t$$j!t$1!~/+!sk2\O2S2k!~O/Q14!xY/6Q2k!sq1!w}+!t]3!#6f'!vf%lO2S2m!#LI,!t$$!#72'6Q2m!t#+g00md!#K9%2I!#7O+1S2n!sQ$Z!{D,!t+%oQ2YO2S2pO3!s^'!tV%oO2S2q!si,3S2rg00n?O3Q!s0$ogp,3locp,1Fp,1Wp,1S!xK&J!tg%!yM2Jp+01I!yM;J!t_&s!wu1tp,2WAQ2L!|_&!t/,2tO2S2uQ2^O2!#:=/!sI+O2Q!{%+2s!u_&v!s7$1Q16f!{B7!{y$J!ts;K!w0&!sD,O2S2w!tR$!{+'11BS2x!vh$a!t:%f0Q2b!sG'f5!t]$l!t]&yg011^S2z!y#-O6S2{!y%$y!s_$S2|Q!sx&_!u4&2]f0!sx+7!xI&2^!vb&}!t'&~Q2zQ2^O1S30O6S31!sa%Q2~O2S32g0137S33!zc+<Q2SQ2VO2S34g014DS35!s|+36!vU$2!w7,!v9%S37!s4'}O2!#O8$!s+%S38g0155Q1TQ1YO2S39!zz$2Q1TO2S3:!s^&1Y!{;&2Q1Z!si'S3;!s/'<!sN'!s\$=g015]S3>g0169!t&%f1O3pB0000i232Ha!v7$3S3?Q3=Q3>!sf'ZO2S3@!tq+!sI$Ag016]S3B!#S@0S3C!s\'!#VR+3D!s:'!sH$E!s4'HO2S3F!uq1GQ35!~%23HQ3DQ!vM,l!vM3IQ35p+01RQ2[p+01PO3S3J!sX-!zC$S!st&K!vI,L!t;$!{&'S!sj$!|V03M!s[&N!sq&3MO2!t#/!sd,Up+01T!sd1O!{^&!t}1P!tD$!#5:'!t/%Q!v3'!#5a,!t6,\!sj3RQ3B!#Xi13S!si'!#E>+3TQ!w5,\O2S3U!sn1V!tZ$!#52/3WQ3T!tJ-o!tJ3Xg017NS3Yp+01W!s[&Zg017oS3[!#5e&[!#ZG$3\O1S3]!s<%p+01!#>;$!#7[%!s7%!~{'>!s5,S3^!#X7+S3_g018HS3`!sH/a!{c&!s4%b!#>|&!so'Y!s?&c!|4%3c!wS0S3dg018oS3e!sS/fQ14!u2&2S3g!sz$!s7%!sz$Z!sM&h!~%%3h!sO$!sz,ig019VS3j!sS/kQ3\!v4'!uh$[!s?&l!vA$!sb'mg01:<S3n!sI/o!sb,!tP%\!s?&p!s3$!sd,qg01:bS3rg01;>S3s!sS/teS3uQ3tQ3Y!zo,]!sh%!#7Y2S3vQ!wv'!sS,^!sX$!{D1w!x8/Q3w!x6,!s3,!to,xQ3`!s>'S3yQ!ww1!t8,_!t=$!t81z!s\&{!x9&{!x92|Q3eQ!sL+}Q!x#1!t&,!yU$_!t&1~!s\%40!xA%40!xA141Q3jQ!sL+2!x:/!t#,a!t+$!t#043!sY&4!xT/45Q3nQ!sB+6!xM/!su,b!sz$!su17!sY&8Q47!su,9Q3rQ3sQ!sE+:eS4;Q4:!xY$!~604<!xF-9!#A>,q!#e=/!sR%=!x%-4>Q3`!sG3?!x/04=!w`%4=!w`&S4!#8~%S4AQ3e!sd3B!wi0!sd%1Q4=!wB2CQ3j!sa3D!wH-o!vy0EQ3n!sT3F!sT,4=!#Bt,!sZ'G!v^&!s]2HeS4IQ4H!vd$!#7P04J!ve-!#F#11>!sT4K!vg/L!vg$!sH2M!vh1K!vh&!#Aj&S4N!se'O!vh$!se2P!vi1K!vi&K!vi2Q!vi$!sb2R!vj-\!vj0S!vj$!sU2T!vk-K!#:H,!s\+U!vl'!s_2VeS4WQ4V!vm$!#=r/4X!vl-!#Hk01>!sR3Y!vj/Z!vj$!sG1[!vi1!#AV%4Y!vi+\!sd']!vi$!sd1^!vh1Y!vh&Y!vh2_!vh$!sa1`!vg-!#7|/4a!vg$!sT1b!vf-!v/,!sZ,c!ve'!s]1deS4eQ4dQ3Y!#E4'4f!v^,2^!#77,}!#7/$!sN+g!vZ/hQ3`!sA,i!vT1gO2S4j!vW$g!vW+k!sa'lQ3e!sa,m!vQ1g!vQ&g!vQ2nQ3j!s[,!#:r,2}!vK0pQ3n!sN,q!vE-gQ2^!sN,r!v?&!sQ+seS4tQ4s!#5L/1GO2S4uQ!#?z'1G!#?z$4vO1S4w!#5b6gQ1G!#OU/!sk%xO!#Av$!tQ,y!#5j/!sL%z!#H\&!s4${Q1<Q3U!s:$\!s:$O2S4|!sg'}!#5m/!sY%~!sS$!tt$2S5!#my$!s7%\!vx%!#uU$!vx,51!#5x/!sl$52Q4v!vV'x!v~/53!#5x/!sT%4!sT,1\!#5x455!#5x2!s]%6eS57Q56!~10!sA%8Q!vz,?!vz7!sU19O!#J%$!tA,:!~90!sL%;Q!vo&F!v1$H!vo'5<!s\'=!~10!s\%>Q!vd0H!vd&H!vd2?!~10!sa%@!v6,59!vd0A!~10!sT%B!vd-H!~155C!~13!s]%DeS5EQ5Df4g01<IS5Fg01<cS5Gg01=IS5H!yf'O2Q4{eS5IO1S5JQ5<f;Q!s3%KQ4|fBQ5FQ5GQ!sW%!}l%Q3beS5LO1S5MQ4kfIQ!s3%NQ4\fP!s3&OQ4NfW!s3&PQ4@f^!s3&Q!#B~72Mp+02LO!#De35R!#6l$5R!#3;&5Sfe!sr&TQ!#Hk02N!s[&U!s[&U!s[+Vf8Q3>Q3=fqf0f1O2i241!#QP$4S5WQ3=Q3@pB1!s5$Xfr!uo01T!uo%:eS5YO1S5ZQ3;p-0p-!#d{$!s%5wg01=jS5[g01>VS5\g01?BS5]Q10g01?kS5^!s1%@TS5_Q!s%1g01A3S5`O1O1S5aO1S5bO1S5cO1S5dO1S5eO2S5fQ!sv'ARS5g!s1%B;!s-&\!#Cj&5hQ!t;$Q5dO2S5iO3S5j!sa+C:S5k!s1&cS5!#gj$@Q2N!wJ$!s_&bO2S5mO3!s\%Q!sW$Q!sR%!w7%n!sP'aO2S5o!sP,!s<%_Q!uC$2S5p!sc'!sX+`O2S5qO3S5rO3S5sO3!s$%g01DLS5tO2Q1}Q5[!#gO$v!s0$g01E8S5u!sg$u!u4%EVS5vQ10f4O2S5wf2Q!s5%6O2S5xO4f1!sQ%!s=&5O2S5yf3!sf+F4S5zQ10O1f7!sP07O2S5{f7Q!sE&O4!s$%g01FRS5|!$#o%1G0S5}g01GTS5~!s;'H?S60g01H^S61Q61g01I>S62g01I^S63Q!sQ&Q60Q!sG$Q!sB$JBS64!sB;fS65!u&%KQS66!wx$2O2S67g01L4S68g01L[S69!sA$XO2S6:!t~$M>S6;O7S6<g01M^S6=!t27f9O6S6>O7g01NBS6?Q61O1Q5}!sS7!s=:g01NdS6@!sY8!uQ9Q!uL$Q!uG%!ym$6Ag01OHS6BQ67O4Q6;O7O6S6CQ!tb'!sp?g01OoS6D!s1%PRS6E!t-$!v4%CO2S6F!s4'VO2S6GO3S6H!tO&!#M:+6IO3S6JQ6BQ!sh$g01Q5S6K!ss$A!sh'A!sU+LO3S6MQ6:O3S6N!u,'8Q!vfB!xz9!vJHRO2S6OQ68!t['zO2S6P!tI&S6QQ!xW::O6S6RO7!tjDQ!sHD!tu@!w?%P!vy'NO2S6SO3S6T!u'-U!v`+U!u0&!tCaH!t&$!u|,V!yLH!t{'!yB/BO2S6W!y/-!#xUN!#x5DS6!}Y$YO3S6Z!tH'D!s+$LQ6WO3Q6IO3O3S6[!uI$!sG%UQ6SO3!yu+!s$,g01QX!uW,!~x$\g01R:f0f2Q5Fg01RlS6]g01SLS6^O2Q1=Q!s6%lf0f2O2Q6^O3dg01TX!uj$2f1O3O4S6_i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#jI$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?i2@4__p!t0%@!#=:?!#>y%f6O2f7O2Q3\g01U7S6`!#B=%6a!#BZ&aQ16f5f6!#@--S6b!#M/'f3O2S6cf8!#EF+!t-&2Rf7O2f!$Cr$Q2Rf8!#D[%6f9!{o$!s{%!s7$8f9O2S6d!sT'16Q16f6Q6XO2!#p'$!$3n$!#oV-!s^$!so$!#d~0!s+>128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q2VQ14!#C9/Sp+02!#iO06e!#7_%f!s-&gQ6!#wN,!sW$!sa$!#|7+2ZQ!s\+h!#cP$2!#jr%6if5fefvp+01Op+02Fp+02OO?i2A7__arith!y|$Ai2B7__sat56!s7$Bi2C!s7&5!s7$Ci2D2z!sT%Di2E2H8!s2$Ei2F3H14!s3$Fi2G3H20!s3$Gi2H3H2!sv%Hi2I3H32!s3$Ii2J3H3!sg%Ji2K3H4!sg%Ki2L3H5!sg%!#uz&16!uL&G!uL&j!x?$S6k!#uG42G!u]$!#G,3Q6j!xe1S6lQ2^O2ei2M3H5!tM%Mi2N3H53!s3$Ni2O3H5!u%%Oi2P3H51!s3$P!tm%i2Q3H49!s3$Qi2R3H4!uI%Ri2S3H47!s3$Si2T3H4!u}%Ti2U3H4!vq%U!ui'V3H4!tB%Vi2W3H4!tB%Wi2X3H4!tB%Xi2Y3H4!v8%Yi2Z3H3!tI%Z!s+$Ji2[3H3!tB%[i2\3H3!tB%\i2]3H3!tB%]i2^3H3!ue%^i2_3H3!tI%_!s+$Ii2`3H3!tB%`i2a3H3!tB%ai2b3H2!tB%bi2c3H2!ue%ci2d3H2!tI%d!s+$Hi2e3H2!tB%ei2f3H2!tB%fi2g3H2!tB%gi2h3H2!ue%hi2i3H2!tI%i!s+$Gi2j3H1!tB%ji2k3H1!tB%ki2l3H1!tB%li2m3H1!ue%mi2n3H1!tI%n!s+$Fi2o3H1!tB%oi2p3H1!tB%pi2q3H1!tB%qi2r3H1!ue%ri2s2H!tH%s!s+$Ei2t2H!t@%ti2u!|,%!xa&ui2v!s7&!sZ%vi2w!|O&!sw%wi2x!s7&!t=%xi2y!s7&!t[%yi2z!s7&!ty%zi2{!s7&!v[%{!s+$C!s+$Bi2|!sC&!tb%|i2}2H!u{%}!|I21L!|I&m!#|9$6n!|I51Lp+01KO2S6o!|L4m!|L3p!|L'~3SB!uG%~i303SB!uC$30!$$i-z!s0&O6O3!$%2%2uQ2_!#7z%a!$$r5!$$g'2w!sO$!#~Z$Q2{Q2|Q31Q3!sO+~!sO&!ue/!#xm%6q!ue&r!ue6M!uj$O2S6s!ue4q!#7;0tO2S6u!$$1+Q!$#K+34Q36Q38Q39Q3<Q3?Q3AQ3CQ3GQ3HQ3IQ3JQ3LQ3NQ3PQ3QQ3RQ3SQ3VQ3WQ3XQ3ZQ3_Q3aQ3dQ3fQ3iQ3kQ3mQ3oQ3qQ!#r{%vQ3xQ3yQ3|Q3}Q41Q42Q45Q46Q49Q!#ml$4fQ4hQ4iQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ!#_j$4<Q4>Q4?Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ!#jv$4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ!#gS$4XQ4ZQ4[Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ!#d9$4uQ4yQ4zQ4}Q4~Q51Q52Q53Q54Q55Q!#]8$58Q5:Q5;Q5=Q5>Q5?Q5@Q5AQ5BQ5CQ5EQ5DQ5JQ5<Q5KQ4|Q5MQ4\Q5NQ4NQ5OQ4@Q5PQ4kQ5QQ5SQ5TQ!#WJ&5WQ5XQ!#Vb,!#@Q<!s%2wQ5[Q5\!#T&3!s%+eO1S6vO1S6wO1S6xO1S6yO2S6z!sZ06xO2S6{!s:1wO2S6|!s:'g!s+$!#VX&6vO2S6}!#UM+mQ!#Tw+O3Q!#Tt8Q!#To,!s+1!#T6%<!#T0%:O2S6~O4f4!s7&9O2S70O4f2!sX'{f6!sc:<O2S7!#Tc%f1!t<F;O2S72O4f5!#UH+!#U~&!sI&8O2S73f<!#Ui0Q!#Ub%!#S0PQ!#S'\1GO2S74Q!#R~175!#LXI9Q10Q23O2S76!#R='Q!#R8$74!#R8+2OO1S77O2O3!#RM,VO1S7!v$$9!#KN,!#REZ!#QW8>O6S7:!u=G1UQ23O1O2S7;g01UTS7<Q6A!tf'!#PZC!t};C!#PDO!tY%WO2S7=Q6SO3!vu36AQ6UO3S7>Q7;!vUf!tb@7!#Sd+24O2S7?!#S_'!w59?O6!vH~!vH&!#Y@+Q6MQ7?!u|f!#X/;@O6S7@!#X/~!#X/,7=!#Uy<MO1S7A!#UJ,7BO2S7CO3Q68Q76!#X@gT!sr$=!srg79!#3\/!srD!#YSJ!#Wh1YO3S7D!#Wk5!s$,Q6\Q6!#IU$!#G<$!#DR$!#UT$8!#VH$!#V@$!#V8$!#V0$!#V$$!#Ux%314__x!sR$31i324__x!sZ$32i335__x10!s5$3i34!s5$1!s5$4i35!s5$2!s5$!#W3$?!#VY$i364__p3!s@$6!#=?P4vQ!#Vc'7E!#Vc$f9!#t|'f<!#W8$!#VI,f=Q14f;!#o5%Q!#W@+6f:Q1N!#Uv$!#W1$5O2S7Ff=!#W1312!t#$@!sf0aQ6d!#Dn,!sl+6O2f>!#Wt6:O2S7GfC!#Ww';O2S7H!#Wi%>Q7BO2f?!#Wz'=!#X3$!s7$!u]$?Q12!$l5&f=f>!sT/Q16f;!#X=-<f;!#X=4=!sH$!#X=K!#X[k31!s+$2!s+$3!s+$4!s+$5!#Xy-!s8$6!#Y#$6gQ4jQ59Q4!#XV$!#wL'!$U\'H!#Xk72}Q6hQ6ifAf6f_!#XS1B!#XX'J!#X]$J!{v$A!#Mm$!#My,D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!sb%K!s+$LQ11Q6l!xr$}!w&&e!s@$M!s+$N!s+$O!s+$!#VB%!s+$Q!s+$R!s+$S!s+$T!s+$U!t&-V!s+$W!s+$X!s+$Y!s+$!#UT%!s+$[!s+$\!s+$]!s+$^!s+$!#U1%!s+$`!s+$a!s+$b!s+$c!s+$!#Tf%!s+$!u&%!#c#$g!s+$!#[>$!#TC%!s+$j!s+$k!s+$l!s+$m!s+$!#Sx%!s+$o!s+$!#c]$q!s+$r!s+$!#SV%!s+$!#cl$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!#R[/!s+$|!s+$}!w<$pQ2~O2eQ2_Q30O!#58$~p!#Q@A!#Px-8!#P{%!%#<%Q28f0!|3%!#Q/3!#Od~!#OdX!#O@~!#O@2!#PxF!#OdykQ5NQ4\Q5OQ4NQ5PQ4@!#OdH!#OmQ!s%%!#OsC!s%'6yO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO2S7P!sr07NO2S7Q!#~Q0!#}l&7JO2O3S7R!sE:I!sE%S!sE'oQ5rO3S7T!#PA/S7U!u>&!s/+!uG+!t%+7S!t+,6|!#Q#/wQ5[g01V;S7V!u~67OO1S7WO1S7XO2S7Y!#R;87WO2S7ZO3S7[!sH:KO2S7\O3!t,'cO2S7]!tZ%S7^!wM-!$%p,1@Q!#[z$S7_Q5qO3S7`!vM:LO2S7aO3S7b!so:!#st'!wu$c!#E=%2S7dQ6{O3!sV&7_Q5oO3S7e!vF-!vH'Q7VQ!tz/!t\+!tC27dQ!ub$!sk9!se,!vm'!vT+7a!x&35m!ua-pO3S7f!#V4;!s?-!#V><73f4!s1'1f>!#TN-f2Q!$+50!sL%0f5!#U1/=O2S7g!sa23!sZ12f>!sT&>O2S7hO4f7Q6~!#U\_!#TcP1UQ1CO1S7iO2S7j!#Tk<UQ1{O1!#Th,2!}m$k!#Q1~!#Q111UQ78!zK%l!#|{&7mQ!#NUF!#PyqlO3S7n!uo+S7o!ur[!#P|8AO6!x'HA!v/$S7pO2S7qQ!#WO~!#WO4F!#W96WO3S7rQ7q!#T;h!tO@P!y1$!$-8$UO2S7s!urL!t#A!$0`1UQ7i!{a'BQ!$,'Jg01VgS7t!x}fBO6S7u!#[~GU!}T'OO2S7v!#Ul$!$,FO!%$l>S7wO2S7x!w--!$33[!$-}R!%$T=!s%8!#Xs-!s$YS7yO2S7z!va$!xd'S7{!wm;CO6S7|!z=eE!vC<77O1S7}!to,~O2S8!sS8U!sV$p!uF081O2S82O3S8!#[t$v!uK'84!u%D!#]oa!}]%6O2S85!#ZY/80O3S8!#]NJ!|^hDO6S87!wLG86Q!vN%8!u&$Y!{_a!ya%!ub-!tm9EO6S89!y^k!#4r$DO2S8:Q!#a^'j!#`jf!#a^$8:!srg7k!#a^O!xv;!t}@H!z7074O3S8;!t?+!sa?86!sa$F!#9WLV!vxa7!t>0!sr+!umX[!wl$!u_J!{O%Z!u_+!#dz8O!#e0q!#e$$!#dx$!#do$!#df$!#d]$i375__x1!s;%7i38!s5$!sD%!t-%!#d{%!s8$6i394__p!sF%9i3:4__p5!s4$:i3;4__p6!s4$!#Rx`!#eH6>!#eH3!#d`%=!#b~%!$=b16f7O2S8<!#di64O2S8=f?!#f?0BQ14f>!#f?2f8Q16Q7Ff@!tK17GQ11f:Q2U!#Mq$!tI$!t,%@O2f8!%BD%<fG!#dx%9f@O2Q7w!sU%!u4$7yf9O2fH!s9%1!t7$~Q!#9C$>fA!#f?'>!s0&6Q16f<Q7~!sW%!t,$M!#eo+=!s@$S8?!si$!#aV%!t9+Q8?O2fN!t:,fC!#g1$D!s7+B!#g1$D!uF'fD!#g1%!%^-&B!#g|$6fA!$\J&!s>%A!tH$fB!t'/fDO2fE!s6&!s{&8!t{,B!$;j$8@!#go%CfBO!#go3D!t50!s8%7~O2!uW%8@!#h3k!s+M!#h]k37!s+$!st%!#hi/!s+$!t-$3!t-$3;f!$3G,!$d~'!x[%A!yF&B!%0=$8!%/m&8AO2S8D!s^'!$e['o!$4w+!%+a,S8E!yx'!$fG&2S8F!sr&!$_a$!$C:%8GO2Q6gQ59Q6fQ8GQ2o!s|,!#j`L!t`+!#jf&5fef4fkfvfyp+01Dp!%@H&Op+01Rp+01V!#j|5Np+02Op+02QO!#i:$!#k-g!zh$!#k1$!$i7/!zJ%8BQ6kO!#kD~!#kD~!#kD~!#kDv!wR%pQ1:O2S8H!{q61pO2Q1qO2Q6n!w]$Q18Q!sP%28!s:'!su$!#ky?!#kw9@!#MHN|O1!s$?S8I!#4}'8I!#Jx27cO1S8J!sS,KO2S8L!#m?:g01WKS8M!v>&!t%'8L!ui$S8N!#m`[!#mZ$!#mf$!#m`K!#m<j!%33-ip+01hO!$mL38O!%335j!sX$!sS/S8P!#>5'Q2ZQ8P!#=v&1>!s3,!$p}'8QQ3`!s>'S8R!%33;k!t=$!t81!#5v&TO2Q14Q8T!t+&!t&'UQ3eQ!sL+V!%33;l!t/$!t&1!%;4%8X!xP&X!$t708YQ3jQ!sL+Z!%338m!t+$!t#1!%8>$!$tU-8\Q3nQ!s?&S8]!%308n!sw$!sr1!$|C$Q8!$|_+8_!$tm%!sB&S8`eS8aQ8`!#ri~!#rir!$t}7Kp+02!%K?4S8b!xm&b!xm&S8cQ5PQ4NQ5QQ4@!#sP9!v~$!#jg$!#j[+vQ10f!vy$d!$?`Z!#LzEA!#Lz2!s[GW!#X/'eO8S8f!scJ!#Yx,8IO2!s1'K!#a:$!#M6-!#LjAQ10Q37Q1!z$+g!#5P%16f1!#E1%h!#DK,128f0Q6ifpO2S8!#;1$!$&oi8LQ6k!#>I~!#>I~!#>I~!#>It8NeO!$Vy$!#=^n!%x>4AQ!%twC8j!#=^+j!t&$LO1S8kO2S8l!$'`;!#=B+!se&8l!#=B%m!#=B~!#=B|8OQ8QQ8RQ8UQ8VQ8YQ8ZQ8\Q8]Q8_Q!#89~!#89w!#7R[!#7HD!#5zWj!#5z+k!#5zW!#5n%lQ!#5d2Q!#5[ql!#5[~!#5[~!#5[~!#5[xm!#5[U!%bg$0O2S8nQ1^Q8nf0p,1SO3S8o!#[#+2Q6tO2g01WeS8p!sZ%f1O3S8qO2Q11g01XBS8r!s@/sf!#Ea,i3<2ivpB113<!#5V6nQ8og01X_f1f0O!#]4$8!#B@$g01ZBQ!t7&Q8sg01[VO!#]Y+2b!sC-!#Wc-!#TD'qQ8s!s3$!#6IN5p+01U!%`P%SO3!%`M2V!#C^%t!uY'!%`J/V!sd$!#G-0u!#Gz%!#Y~$u!%`G:Xp+01W!sa1v!#JR/!t>'!$=-4Yp!%[-'Q!%]{-[!#L\+3lO!%]$&!#IB&w!#cI,!%]i$!#Iu%!#LU-3p!#F?$3p!tZ0Q!%]F$!%Zx$Q!%]84]!t2&x!wR&x!#Kh/Q!%]0$!sK%!%],2^!#KJ2Q!%\z$^!sT2!t7%_!s<$!s0$!sV,rQ!%\g$!sC%S8yeQ8yQ3Y!%Y7&!#P;+43!vA,44!vA$!%Xe&!v<0!s;'!%Kj08!v:%48!v:3!%XW&!#O<;cp+01b!x\1!%\#%8{!vR&{!vR3Q!sI&!#O68d!s~$!sy1|!vj6Q!s<'!#O07!xE$d!sl1}!sV%8}!w$1Q!s?&S8~eQ8~!$C]~!$C]~!$C]j!#O~7P!$Nq$!#O~390!yQ%9!%:X$O2Q!%Es4Q!sQ&1!sQ&!%T/$O2!$DfE!$DiQ!s%%!$>R&!$Ao45_Q7XO1S92O1S9!$eL$94!$AR893O2O3S95!$Aq9MO2O3Q5i!$Ac%96!$?g5!$@K'7PO3S97!$A\27QO3S98!s=36z!$@4,!$@6;!u/+!tq+!$Fg'!sy+7]Q!$@$3S99!$H33!t_+\O3S9:!$@},!tb+{!si0;!si&!s/+7VQ!uy>5nQ7Z!$pt'!v#+!tv,!$C0&9:!uo-!us5!u1>!w|&2O2S9<O3!tM4Y!s:27_!wE$!tO3!sv,iO3S9=Q7`!t[2!wN4<!sj'Y!uM,!$J/&!vM&>!vM3!s/,>!s/-!$Da4!s$/!$DmC!$rS'!$sd&6~!$sd'7hf@!$rT0!$sZ771f9!so-!$E9&7gf@!#ZW%@O2!$E1/72!%JU1?O2!t93!$E3~!$+<$=!$Dx;8J!}_$7j!$>`e<Q7uO!$@w~!u6$!%A8$!uB%GQ6PO3S9?Q6I!$>N%!%H$c7|!tOB!$v$'W!#5x$@!$Cp~!$Cp5G!x;,7rQ9@!$Ij~10Q!%J`$7k!#a2&9A!$3AD8Q!$D+N!wN:!$9RO!$97CF!td$!$AbD7{Q!$8<&!$8^8F!$vKF!tZA!$FP&7l!zs%!$7ZK!$<^Q!$3a?5!$8|1!#WED8:!{c'yO2S9BO3S9C!vuJ!yIAz!tZN!tA&k!$5j+!wTa!$B[$9B!wIJ9A!t<a!$BM,8:!$BM$9D!xmy!z~9G!$R+C!tk$9DQ8!#\j&!$BGg!u\-!tg9HO6!$BDi79!$B9+!${}g!s}&k!%+&%8Q79!s}g!$[$%!$BD~9?!z-074!#8|'!s^BD!s^$G!#7lL!tTE!}j+!wRa7Q7<!%Z_+!src!u\/!sr+!$C_\!$W6,!sS@FQ!$C_TO!$Cc~!$Cc%!s+$!st$38i3=5__x1!s;%=i3>!s5$!$C3$!sn$!$Co0!s+$!%&_$!tL$3;i3?4__p!sv%?!#Qwh!$Cn';Q!$Cn'@O2f9!$Cn6?O2fA!$Cn47!%Yf$!$Ck-8=fA!$Ca0DQ14f@!#TL%E!$Cd-9Q!$Cd$B!$Cd1HQ11f;!$Cd'!#cl%f!s=$9!$CL38O2S9FfIO2O2fJO!$D=0CO2f>!$D=&Q11Q26!%&],?fCO2S9G!sz4!sI&9Gf>O!#dQ+>!$C5&2Rf@!s0&!$B-%!$DE/!&C]$6!$Cm%~O2S9H!$DE89HO2fR!t/'16fF!$DE$G!s7+D!$DE$G!uN'fG!$DE1D!$Cn$6fG!$DE0G!$DE$D!s9-EfF!sq'4Q1!t4,!s0&!$DO,D!#~D$9!&YL$afEf!&Wi/O2fF!sb$fGQ9!w?$!#eJ-!s+~!s+7!$DCw3!s\$3!%`5/p!$DO9!s+$?f0Q8CQ!$C{$!#ll'yO3S9JQ!#lb'!s6$!&7T%9!&6L-!yc'9J!wZ'!#]m%!#j`%9L!w|&!#^l,Vp+02!#j]09!%R:%9!%}A$Q59Q9NQ9L!$DV+M!$DV;!$=f'!$D_-U!tR%9KQ9JQ2ZQ!t/&!%_Z%!tk%!$Dn/wf|p+01Gp+01Hp!$Dk&Up+01Yp+02Ep+02Ip!&#z&Qp!$El'p+02TO!#tG$!$Dul1!%aY,!&Y,%9O!{D&P!{D%!%aY/J!tn$O!#ba2Q9!#bu/O2!xR,mO3!wz%!xT+mO3Q9PO!$Ey~!$Ey~!$Ey~!$Ey{!xV-1!&T0$S9Q!%[#$9R!xV5!$LG$N!xV6Q!xV;2!xV42O3Q9RO2O2S9SeQ9Sei3@2S!wm$3@i3A3HivpB013A!s+$<!u$$!$0LV6Q2ng01\fS9T!#7w+!s;%^=S9UO2!$/];!sx&p!sx,6uQ16f0Q!sr/f0Q9UO2Q6r!sm-!sU&o!%5N'!&~f&p!%^\$!sv/Q2p!sw$S9V!tn,p!s{$S9W!s~'+01G!sY$s!sz%!%l631!&3'%9X!x'&Y!x'6N!#4x$!x'5X!x'29VO2S9ZQ11Q9WQ9!sw$[!#xP%!#5y%!#xP-OQ!#u5'!xv%>!ye,!#xM3!s=%Q!&W&4!$F@%9\!#7Y$9!#xE$!#xZ1!sK%!#xZ5!#o-&]!vd%9]!#xZ6!sK%!#xZ2!&7'$!#xZ4R!sT2!t7%!$G3$!s0$!sV,K!sF,!$Gi$Q10Q3YQ!&]l%!#xY+8uQ!$IR/!#}N$!vR$!s3,!#xa-!#}p&!$IL:Wp+01V!x-/S9!$F7%9_!vh&_!vh3Q!sI&!#y02!#~J%S9`!vd&`!#xl4v!vb4!t[,!y7$!yc0S9a!v|6Q!s<'!#xl7!w[$Y!sl1!$Ep$Q9b!sl+2ZQ!s<'!sf2[!sk$!{M510!#y4A2oQ!&RZ%0!#xnA2lQ!&KW%0!#ydA2\Q!&Oi%0!#yFA2}!sJ$g!s+$!#yL?4x!ui$!t$$!#yRA!#^o$HQ10f5!&A:$9c!#Kf+0O2S9dQ14f0!&DR&9ef=!sO&f!sO,!$#j$f8!sL+gfE!&@=$9h!sL,@O2Q9EO2S9ifM!sE&j!sE,H!sk%H!zL&S9kfU!sL&l!sL,P!sL%!$RF&S9mf]!sL&n!sL,!y{$4f!&d>&S9o!#zz-f!z~$4f`!sE+pfm!sk&q!sL,h!sL%!&x$&S9r!$1<1!$16+f1Q5YO1S9s!#{Q4!w%$!s%8!#{306}!#tu&!#zL'f!#uN+jQ5p!#tE&!#v>'rQ7f!#ve'S9t!#t=&!s//!#tF-!%i;D{f8!#sI,!#tF1!s2+!sg2!%hZ%!#sw'3!sk/!#su$x!#sOF!#ik:mQ!&7VF!%5oE!#^,?>Q6B!#[LL!#ctg;O6S9u!#`lJ!}c%!|O$!%0{%!#iQh!uj-!tu9<O6S9w!#iBjv!w$~!w$4=!#gvH!w'+!#ii$x!#h+r!wn'Q7:!#gld!%$%,7k!#dc0!s}&!#aAF!sf%D!%2-,CO1S9yO2!&<O7!#`kp!#`%=!#6;J!#7L&7O!#9v$!#_''!&:A$6c!#_Z0!#B=$=f7!$zd'!sg$6d!#]<,9!%b`$!#KU$>!&:0$!sQ$@Q!#Gu&f:!#\i%z!#\i9z!#`b$O!#Iw&9!sm%6f;!$xG37!#S7%{!#HZ$f8f7O!#H70!sN%9!%b<$!wa$!#[YP!#ZcS!#Z3<!#Z#'8EQ8FQ14f!&cX$fg!$v%-9!#L7'!#V}%fafhfof6fm!$uZ2VfuO!#V}$!#W=$!#Q_$!#Qk-!#T_$!#R'$!#RO$!#Rs$!#S?$!#Sc$!#T/$!#TS$Wi3B2r!zT$3Bi3C2q!s2%!#R=$!#UO;i3D2r!{8$3Di3E2q!s2%!#SQ$!#Ug;i3F2r4!sP$Fi3G2q!s2%!#Tw$!#V#;i3H2r3!sP$Hi3I2q!s2%!sD%!#V?;i3J2r!&1Z$Ji3K2q!s2%!uB%!#VW;i3L2r1!sP$Li3M2q!s2%!#Y,$!#Vo;i3N2r0!sP$Ni3O2q!s2%!#YW$!#W/;i3P1r!sO$Pi3Q1q!s1$!#Yy$!#WE:}Q9ZeQ9ZeO3i3R2HL!~^$R!'X`$!#Rr0MO2Q8MQ9ZQ9[!#HrM!#QG$!&^M$!#QG/V!#M{+8tO!#Po&!#_]$!#QG3!s=%!#QG5!$nY%9|O!#M]$!$Eh$!#QG1!sK%!#M_/3!'4'%3^!#Q:6X!#Lh1!#Q:$!&q,$!#Q:4Y!sT23h!#LK$!#Lt+p!$Ml+10Q8wQ!#L'y3Y!$sk&!#R+,S!#R+0!#Rz$O2Q8T!#Q|1S!w'5!$rw$4Q8X!vv3!$rt&!#QU3!$O{%9}!w#%9}!#QU4[!v}4!$r#&!$K#2!$Ni4!#PQ+op+01n!#7S-S9!$NT%9~!#Q9/~!wA+!#h2-!zD$oO!#Q97!#Ok~!#OkBQ9cQ9eQ9fQ9gQ9hQ9iQ9jQ9kQ9lQ9mQ9nQ!#M_$9pQ9qQ!#L~=Q!#LwJ!$CW9!&6U-!$Bs'!#L|+9=!$BU&f!$C&,!$BN$:!s|'!s/0!#LtD!#L3%2Q5w!#LP;!&6m'xf6!%_R8!sO,y!$A3H!#FMP8!#FMB7l!$=F~!$=F5UQ6BQ!%]6,!#NB`rQ6B!$%tL!#J@Q>!#J$GPQ7!#Mto!uD-R!wWG!%R}D!umQ!#PnH!us+80O3S:1!#Loq:1!u{'!#PVe:1!$-J1!zgH!uW%Z!#L^+7}O1S:2!$nB'!sG%LQ6Y!#Loz!#Lc^<f6Q14f5!#<1&!$'u'4!#L\%7!#L\3!$'2$2O2f5!#Lc':Q11Q8<!$&y36O2f;!#Lj,8O!#Lj&>!#Kw+8!#Lj$:3!#Lj8:3!%K>$O!#Lj'!$%c$!&a4'Q9{Q:!#LF$f8!&/7V!#L>H!#L2K1Q12fg!#L2=S!#L'>!#v-$!#L'kpB213!sz$!#KwB!sJ$Dp!#KkE!sJ$Fp!#K_E!sJ$Hp!#KSE!sJ$!t4$!#KGB!sJ$Lp!#K;E!sJ$Np!#K/E!sJ$Pp!#J}G[eQ9[eO3!#Jw+n2001000010211000!s'$Q2nQ2z!%I]+1!&-JG>i3S3LS!#NI$Si3T2H!#PG$Ti3U2H!#Ou$Ui3V2H!#MY$Vi3W1!v]%W!'cB+!'bh&O1g01_T!s9,!#B:<!$rJ%!$pQ,!$h`G!$gpyNf3!',;%J!',;$pB0124S:4Q5XfK!#j6$:5!%#K\e!#8/'8e!$~^F9d!%5Z'!#39$f0p!$mq&bO!&`F$!}l%!$%@$!$%L$!|^%!}&%!yj%m!#3#$p!'N+$!{L%!$'-v}p!yL$p!tN+3!~L%!$'F?3W!y6~!y6w!x}$Q!xv^!#=t@!$G]$!%<q':6!yK+:6!yKG!$<i$0O2Q15!yR5cp!'Ok$!s\$!yRJ4!yR&\!yR~!yR[O4O!#?f$0!ux$~!%$H$n21!#5t$0012!s/&!sV%i3X4FKB!s4%Xi3Y4VSZ!&J\$Yi3Z4INF!s4%Z!sp'0!sp60!sp$[3cf!s3%[!sS%i3\1x!sX113\!tJ-]2A!#65$]i3^2A!#9H$^i3_4VLOC!s4$_i3`3VAB!s~$`i3a3VIM!s3$a!t`Eb2RV!s2$b!sR+1!sR;c3UZ!$J}$c!sSEd3UZ!$KL$d!w$+!sS<e5VLOC!s5%e!t&Ef3FK!$4n$f!sSEg3FKR!s3$g!sSEh3TOP!s3$h!sSEi3IN!w<%i!sSEj4FR!$NU%j!sTEk4AB4!$Ms$k!sTEl3A!xm&l!sSEm3ALS!s3$m!sSEn3ALO!s3$n!sSEo3A!uX&o!sS?213W!sL$Ri3p2H!#@1$pi3q2H!sd%qi3r2H!z$%ri3s3len!s3$si3t1!we%to").
Qed.

    (** V's shadow: untouched *)
    Lemma warmA_disjoint_Vsh : disjoint_from W (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)).
    Proof.
      afacts. destruct VLOC as [(cf & INF & VSZ) | VST].
      - apply warmA_disjoint_shadow; [nums; lia| unfold A_V_SIZE; lia| | right; lia].
        pose proof (FKA _ INF) as FK. cbn in FK. nums. lia.
      - pose proof stk_sh_bounds as (SB1 & SB2). rewrite nshz_val by (nums; lia).
        pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + A_V_SIZE - 1)).
        pose proof (div8_bounds (ac_sp F)).
        pose proof (proj2 lsh_bounds) as LS2.
        eapply warmGA_disjoint; [exact WA| left| right| | | | |]; rewrite ?shadow_of_div in *.
        + nums. lia.
        + assert (ac_sp F / 8 <= V_A F / 8) by (apply Z.div_le_mono; nums; lia). lia.
        + nums. lia.
        + right. nums. lia.
        + right. nums. lia.
        + intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
        + right. nums. Z.div_mod_to_equations. lia.
    Qed.

    (** at or above the auxv bound: untouched (V below it) *)
    Lemma warmA_disjoint_above : forall A n, ac_ab F <= A -> disjoint_from W A n.
    Proof.
      intros A n H1. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply warmGA_disjoint; [exact WA| right; lia| right| right; lia| right; lia| right; lia| |].
      - unfold HIGHMEM_LO in SB2. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in SW. lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** the image globals' shadow, and the shadow of a heap block's byte: untouched *)
    (** Orig/ r1: ONE MORE PREMISE, LAST: the byte is not one of the arms' locals *)
    Lemma warmA_outside_shadow : forall a, 0 <= a -> a + 1 <= ATOP -> (a < ac_fr F + A_FK_LOC \/ V_A F <= a) ->
      outside W (shadow_of a).
    Proof.
      intros a H1 H2 H3. eapply disjoint_outside; [apply (warmA_disjoint_shadow a 1); lia|].
      rewrite nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    (** r3: the shadow of the stack at/above sp is untouched (presFA's shadow clause, ArmStmtA r7) *)
    Lemma warmA_outside_shadow_hi : forall a, ac_sp F <= a -> a < 2 ^ 47 -> outside W (shadow_of a).
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#'ALp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000NS11g00:7S12p,1FO1f0O2g001HS13f1g00@ag00;FS14g00;dS15g00<IS16O1O1S17Q!s@$A>S18Q!s%,5Q!sG'9O1!s/%:O1S1;O2S1<O2p,3AOKg007Np,2rc!tL$2g008bS1=g009=S1>Q!tu$9WS1?Q!tp'Q14!t,$!s%/!t9&@O1S1A!s2%BO1S1CO2S1Dg000jS1EO3S1FQ1=Q!uk$1dS1Gg002AS1H!tR$!t&9!s%%B!u<%O1S1IO1S1J!s2%KO1S1L!u/$<nS1M!tq%O2S1N!t7%Q1GQ!s='g00>=O2!u@+O2S1O!sM'2!sJ+?RS1P!sH,Q!sH'!s:&Q1<O2S1R!s=$>Q10Q1?g003`S1S!sH'!un$TQ!ui%UQ!vo$AcS1Vg00B:S1WQ1Wg00BZQ10O2!s'$g00C`!tR+E0!tO&3S1X!vQ+F!wL/C!sZ$F\g00GoS1Y!sW&!u&$Z!tA%I=S1[!vy$g00JNQ!sK,S1\!v8$\g00KbO2O3S1]!s[%M;S1^Q1VQ1^f0g00NPS1_!t\'Q!sv,O_S1`f1O!w%%!s0$g00Q3S1af!tU$O3pB1000i201bpB1120S1b!t3%RGS1c!vZ$0!uT$VQ1^g00RaS1dg00T6S1ef0O1Q!vr'g00UKS1ff0!tU%!t`-1Q!y^$VfS1gg00X7S1hO2S1iQ!sU&2O2S1ji211cpB0121S1kO2S1l!tI%g00YIS1mQ10!t6$YiS1n!{`%ZIS1oQ!s4$!u\$!z\2!|y+!s//5Q!}?0A!zw'!s$=!s~1!si+!|c&pO1S1qO1S1rO1S1s!sZ$2g00[`S1t!u'$O3O3g00\@!xP0uO3S1v!v}'!uU%!uB'oQ!sa+Q!sO%w!w_%]Qg006AS1x!y~'!vj$y!{k'!}V;!s%5!v%2!s;%!uC$zO1S1{!ut'S1|O!v=@S1}Q!t]'O2S1~!~8-!tt020!}[+!v?$^bQ!{}02!s'$2O2S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?g01`hS2@p,!}|$aBS2Af4O1O2f0Q1FQ2?!tp$NQ2>Q!sL%Q2Af8!sG'!s>$1=Q1OQ2=!sG-<!sG'!s>$1=Q1QQ2<!sG-@!sG'!s>$1=Q1RQ2;!sG-D!sG'!s>$1=Q1UQ2:!sG-H!sG'!s>$1=Q1XQ29!sG-L!sG'!s>$1=Q1ZQ28!sG-P!sG'!s>$1=Q1]Q27!sG-T!sG'!s>$1=Q1bQ26!sG-X!sG'!s>$1=Q1lQ25!sG-\!sG'!s>$1=Q1vQ24!sG-`!sG'!s>$1=Q1wQ23!sG-d!sG'!s>$1=Q1yQ22!sG-h!sG'!s>$1=Q1~Q21!sG-l!sG'~Q21g00dAS2BQ1l!#8y-!#4J'O2S2CfA!}:$3FS2D!u1$!#7F$d[!#:y'!|LP!s%A8!s%:!sA>!s%5!#3f$2EO1S2F!}1:2G!s1,H!sJ9!s$GS2IQ!#={'O2S2Jg00ec!v9/!#>AD!s%S!uq=2GO1S2K!u-E!s$B2S2Lf!x\$!#:k%k!yY-t!yY'0Q1j!yz$VQ1^Q1dQ1e!#;}$!#>m'ff1!#:t6i!s@'!zy/x!s}'!st-3!st23!st<!#4T$Q!s^&5!s^25O1O3S2Mf1O2!#>$&Q1`Q2MO1S2NQ1GQ2NQ1a!s7$O2!{W$fk!#75,Gg00hVS2Og00ibS2P!xF2AO1S2QO2S2RO2!s8$I!ve%SQ2A!#C1-Q1LO2S2TO1S2UO2S2VQ11!sJ$!#CB&1S2Wg00j?S2XO2S2YO!~#$2VQ2Y!vM-~!vM&!s>$g00l0S2Zp+01BO1!u/%g00mGS2[Q2QQ2P!sA$Q2QO2O2S2\!sP%2Q13!s?%1GQ2\!sE&O2Q2Z!t_-!u~&!sp'!#3-+!uh%]O2S2^!#ES,Q13!#3R,GQ2^!t#1!|>+!t$2RO2S2_!|^/!sp$!w/,GQ2_!sq+g01am!t6+p+01EQ2QQ1tg01=jS2`O1Q1mQ2`O1g01F4S2a!#A?%1FRS2b!s3'JBS2cg01GTS2d!s;'H?S2eg01H^S2fQ2fg01I>S2gg01JfS2hQ10g01KQS2i!{n$EO2S2jg01UTS2kQ!s<%!v=%lO4g01M>S2mO7g01QXQ!t6&Q2gO2S2ng01R:f0f2g01<IS2og01RlS2pg01SLS2qO2Q1>Q!s6%lf0f!vg$qO3dg01TX!tO%f1O3O4S2ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!w%$E!tz&sf0i257__arith!sG$5g0137S2t!wL+=Q2JQ2!{,$ug0155Q17Q1;O2S2v!st&17O2S2w!|L$E!sB$!s?'<O2!#Gc$S2x!s/'y!sN'!s\$zg015]S2{g0169!t&%f1O3pB0000i262HapB0126S2|Q2zQ2{!sf'<O2S2}!s}%pB1!sI$~g016]S30!#K$0S31!s\'!#MK+32!s:'!sH$3!s4'DO2S34!s~+000S35g014DS36!{u237Q!sm+!s7%8!s4']!ur'!sj'9Q36!{F-!sU%:!tD'!{m-!sj,R!sj3;Q30Q!#N_03<!si'!#=^+3=Q!uF,TO2S3>!sn1?Q36p+01L!tU$!sP%!s6$!tM0Pp+01N!tx&@!tZ1g017NS3Ap+01M!sI$g017oS3B!#P]%2Q!#PG$3CO1S3D!s<%!sw%1G!~c&3@O2Q1?!t5,!#N,+g018HS3E!sB,Q2s!#7J&E!s[&O!tj&F!z1%3F!sk&!si,oS3G!sP,Q13!tf&2S3H!st$!s7%!st$P!st&I!v0%3I!sO$!st-9VS3J!sP,Q3C!ub'!vH$Q!t2&E!u:-:<S3K!sC-!sY+!tA%R!s<$!s0$!s[/bS3Lg01;>S3M!sM,S3NeQ3NQ3A!y]4OQ!w$'!#6@31?!sT4P!w,,S3QQ3E!sH4R!w303P!v~&!un%O2S3S!se'TQ3G!se4UQ!v|/!se%1Q3P!vo0S3VQ3J!sb4W!vu-R!vk-S3XQ3K!sU4Y!sU,3!#=>,!s\,ZQ3LQ3M!s_4[eS3\Q3[!vm$!~31]!vl-!#:x0!#\/-!sR%^!vj/_!vj$!sG1`!vi1^!vi&!#;l&S3a!sd'b!vi$!sd1c!vh1^!vh&^!vh2d!vh$!sa1e!vg-]!vg0f!vg$!sT1g!vf-!#=u,!sZ+h!ve'!s]1ieS3jQ3i!vd$!#4F0kQ!~j+1C!~j&lO1S3m!s<'S!vz-[Q1CQ2P!sk3nO2Q1T!w&/o!w&$!sL1p!#9g&!s4$qQ1=Q3>!s:$T!s:$O2S3r!sg's!w,$!sg1t!sS$C!~x&u!w8&1C!tJ$!x%$T!w82v!w8$!sl1wQ3l!vb'n!w80x!w8$!sT1y!sT,1T!#7d+!sZ+z!w8'!s]1{eS3|Q3{!zv0!sA%}Q!vz,2!vz7!sU1~O2Q1D!vz-40!z~0!sL$41Q!vo&!#>{$D!vo'4!v%'43!zv0!s\%4Q!vd0D!vd&D!vd145!zv0!sa%6!vd-~!vd/47!zv0!sT%8!vd-D!zv549!zv3!s]%:eS4;Q4:f4Q2og01<cS4<g01=IS4=!ya'O2Q3qeS4>O1S4?Q42f;Q!s3%@Q3rfBQ2oQ4<Q!sW%!~,%Q2seS4AO1S4BQ3afIQ!s3%CQ3SfP!s3&D!#:f2o!|\%4E!~{%4!st'f5Q2{Q2zfZf0f1O2i271!#AE$7Q2zQ2}pB1127S4Ff[!t[017!t[%weS4GO1Q2xQ!#c+%tQ!#GR1E8S4H!#F`$EVS4IQ10f!xN$Jf1Q!#Gl%O4Q!#Gi+G0S4K!#FT+eQ2f!s%$gQ2c!s=9!#Gg%L[S4L!tS$6O2S4Mg01L4S4NQ!s<&!#kH%2S4OO4Q2mO7S4Pg01NBS4QQ2fO1Q4PO8Q2nQ2r!#Fo$!#Fc$!#FZ$i284__x1!v>$8i294__x2!s4$9!ut'1!vf%Q11f1f2!#@`,128!s+$9f0p+024!yF+p+023O!t1%5i2:7__sat54!s7$:i2;!s7&!sH%;i2<2z!#Gr$<i2=2H6!s2$=i2>3H1!t~%>i2?3H18!s3$?i2@3H2!sv%@i2A3H30!s3$A!y9$!tU,1kO2ei2B3H3!sT%Bi2C3H3!tH%Ci2D3H3!t0%Di2E3H31!s3$E!st%i2F3H29!s3$Fi2G3H2!tP%Gi2H3H27!s3$Hi2I3H2!u+%Ii2J3H25!s3$J!tp'K3H!w9&Ki2L3H!wL&Li2M3H2!tB%Mi2N3H2!u?%Ni2O3H1!tI%O!s+$?i2P3H1!tB%Pi2Q3H1!tB%Qi2R3H1!tB%Ri2S3H1!ue%Si2T3H1!tI%T!s+$>i2U3H1!tB%Ui2V3H1!tB%Vi2W2H!tA%Wi2X2H!uc%Xi2Y2H!tF%Y!s+$=i2Z2H!t>%Zi2[!x>%4!sU%[i2\!s7&!sr%\i2]!x`&!t7%]i2^!s7&!tU%^i2_!s7&!v7%_!s+$;!s+$:i2`2H!uF%`O5Q11Q2]!#Dm%!#3I+Z!#8\+!#T=4!#8\&!#38$RO2S4S!#Ir,Q13!#<G/4S!s}&O2g01bRp,3locp,1Fp,1Wp,1SQ2Ap+01GO1p,2WAQ2BQ13!s;,Q2!#;I&!#>8'!sA'O2g00kRS4T!|k$G!u?&G!t@$Q2OO2S4U!sA$3f0!sn$i2a1z!}I$ag011BS4VQ10Q2W!}T'Q2XO!}j%af5!sy$]!so&Wg011^S4X!#83+1S4YO6S4ZQ11Q4W!sb$S4[Q!s{&!tI%1Q2Sf0!s{+7!tv%Q2T!v`&\!t-&]Q4XQ2TO1O6S4^!s^%Q4]O2S4_Q!#Ro+2uQ36!sd,`!#7n%!vC$!#MP'4\!#Nw14aQ2vQ2yQ2|Q2~Q31Q35Q37Q39Q3:Q3;Q3<Q3?Q36!xN3bQ3=!s~-!#Ow24c!#O/%!#J@%4dQ!#O2'R!#O24!u+'e!sm3fQ!#O0$!yC%S4gQ!#Np-T!#Np+4eO!#Np&T!yo'!#<Z'hQ!#Nn$!t5'i!#Nq5U!sB&j!#;1%j!sl&!sj'kQ!#No$!sN'lQ!#Ng4V!sB&m!zW%4m!#?<1nQ!#Ne$!sN'o!#Nh2W!s?&p!#?E/qQ!#Ni$!sD'r!#Nl2X!s?&s!s3$!s_,t!#?J$!sI/ueS4vQ4u!#G>/!sA%w!#J|,!}_11?!sR3x!v}/y!#Fx/!sG%z!w%04x!vt&x!sE&{O2S4|!sg'}!#Fx/!sH%~!v~0!sg%1Q4x!vq150!#Fm/!sa$51!v>,4!#Nh/52!#Fm/!sT%3!sT-x!#Fm454!#Fm2!s]%5eS56Q55Q3OQ3QQ3RQ3TQ3UQ3VQ3WQ3XQ3YQ3ZQ!#O1%]Q3_Q3`Q3bQ3cQ3dQ3eQ3fQ3gQ3hQ!#Ko'!}t'57!wQ,2!{K/\!{K$!sN,8!wM-59Q3E!sA,:!wG058!wG%58!sE$O2S5;!s^'<Q3G!s^,=!w>0!s^%1Q58!w>2>Q3J!s[,?!vb-\!w80@Q3K!sN,A!sN,58Q2T!sN,B!w+&!sQ+CeS5DQ5CQ3kQ3oQ3pQ3sQ3tQ3vQ3wQ3xQ3yQ3zQ!#K9%}Q40Q41Q43Q44Q45Q46Q47Q48Q49Q4;Q4:Q4?Q42Q4@Q3rQ4BQ5;Q4CQ3aQ4DQ3SfW!#G%$5EQ4|f^!s3&F!#3'12C!tk&G!vl&G!vl+Hf7!#G9%i!#CQ$!#G4$S5IQ4FfjQ4GO1S5JQ2xp-0p-0!#D#&!s%/nQ2`g01>VS5Kg01?BS5L!#Ex$?kS5M!s1%@TS5NQ!s%7g01A3S5OO1O1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO2S5WQ!t-'ARS5X!s1%B;!s-&\!#Ft&5YQ!tK$Q5UO2S5ZO3!s^+C:S5[!s1&cQ!#h;&5\!sW'SO2S5]!sW'Q!sR$Q!sE,!sS$^!sE,!s<%PO2S5_!sS4OO2O3S5`O3S5aO3!s$%g01DLS5bO2!#J`&O3!#Jb&Q4HQ10!s+0!#JU%f4!s<'IQ10f6O2S5cf6!#Jt+O4f2!sC&5O2S5dO4f1!s7&3O2S5e!#K@+Q!#K;8g01I^S5f!#KWSQ2jQ!#KB/5Q!$8s$S5gO2S5h!#KJ&5ig01M^S5j!ss7f8O6S5kO7Q!#Kj'!#M38!u5<NdS5l!u5Vlg01OHS5mQ2j!tz&O6S5n!tW+!se@!un&@O2S5oQ5mg01PRS5p!y|%Q5S5q!t4%Q4MO3S5rQ5hO3!t6'8!udC!wWX!#pV$IO2S5s!wb-pO2S5t!wU+uQ!wP:9O6S5v!wPE5u!sHC!tu@!vB$Q4O!t~&!#~#5KO1S5w!#|P+S5xO2S5yO3!uL-8!~V+z!uQ&!tdf5t!td'LO2S5{O3S5|!tC$O!t3hoQ2kg01cl!wv,17O2g01dOQ1:O1O3S5}!wq+~!t<azQ4NQ5o!su'60!{AI!wg&M!wg=!s%@!$&0DS61O2S62O3S63Q2k!y%,5{!|2-!s$1!#W]:!#WU$!#WM$i2b4__x3!s4$bi2c4__x!sH%ci2d4__x5!s4$di2e4__x6!s4$ei2f4__p!#XI$fi2g4__p!#;a$g!#;N<!#<b%f5O2f6O2Q3Cg01U7S6!#uS%S65!#?'$!#NH%[Q2Qf2O2f7!#AE+!#QU&If6O2f9!#@T$2If7!#PB%Gf5Q5x!t/&!s7%9!z[%66!s:%3f9Q1<!sD$f9f:!#>0$1Gf8Q!w+%7Q66!#Ku0!s+J!#Zq'!s+$!$BY$c!s+$d!s+$e!s+$f!s+$gf0Q2L!tH$?p+02H!#<P$6!#CM$Q68!#mU+!sE%!#b,+!$'q&2P!s_/9f4fdfnp+01Gp+02:p+02>p+02Fp+02GO@!xl$5i2h!#V'%!#W$$!#\%$:!s+$<!s+$!#WL$!#X>$!#Y3$!#Z$$Ei2i3H3!#Wq$ii2j3H4!yi%j!v`%!t`&=!t`&:!vn&;Q2TO2ei2k3H4!sd%ki2l3H4!#Yw$li2m3H4!t]%mi2n3H4!#WW$n!t+%i2o3H4!{&%oi2p3H4!#XH$pi2q3H4!#Xf$qi2r3H3!#Y+$ri2s3H3!#YJ$s!u$'t3H3!tB%ti2u3H3!tB%u!s+$B!s+$C!s+$D!s+$!#]^%!s+$F!s+$G!s+$H!s+$I!s+$!#];%!s+$K!s+$L!s+$M!s+$N!s+$!#\p%!s+$P!s+$Q!s+$R!s+$S!s+$!#\M%!s+$U!s+$V!s+$W!s+$X!s+$!#\,%!s+$[!s+$\!s+$]!s+$^!s+$!#[B/!s+$hi2v!x`&!ur%v!s+$Z!wz/1I!wz&<!#WB$6=!wz'w3SB!w3%wi2x3SB!wM%x!#ZM,4X!s0&O6O3g01WK!#Zm1U!}[&W!#Zg-Q!#Zb$4!#Z#,!sC$HO!#H2&aQ4ZQ4[Q4^Q4_!sU&6=!sU%Q4W!#YY+!#X{04`Q!#XKI4bQ4cQ4dQ4f!#O/Ip+01Y!vI&>!#WX/Z!#O3+!vp%Z!sM&?O!#We&!s8%!#O?,6@!#We%!sR'A!#We5[!sB&!$5d$Q6!$5{&!sj'C!#We%!sN'D!#We5!$68$S6E!wO%6E!#OZ06F!#We%!sN'G!#We2]!#4D$!#Of,6H!#Wb%!sA%S6I!#Wb2!#yf$!s0$!s\,J!#W_+!sF%S6KeS6LQ6KQ4wQ4yQ4zQ4}Q4~Q50Q51Q52Q53Q54Q!#TBL57Q59Q5:Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ!#Q2~!#Q2&SQ4DQ4|Q5E!#Pv2!x+%S6M!x<&!$-G$O2S6NQ5FQ3a!#P|$5IQ4FQ5J!#pU,!#pX3!#LX&Jf1Q!#K}E!#HkAMQ4NQ!#DG4!#A,H4O!#E?$!#DA%z!s7$!#I0+!#?nE!#?f$!ub-1!$9>%!#=X$1!s2%Gf3f2O!#pT7!#<a$f0Q69Q2OQ2]frO!#9;$!#;,S!s+$i!s+$j!#3q$Q1GQ6:Q2OO2O2e!s@$k!s+$l!s+$m!s+$!#:K%!s+$o!s+$!$:p$q!s+$!uv%s!t&-!$;#$!#9r~!#9r~!#9rI!s+$!#9g&!#8/$I!#9%'IO1O!#:1$w!s+$xQ2WQ4YO6O3!#8l&UQ10Q3B!|U'!#b'+g004oO2S6Of0!#C[$0Q20O2O2O1!#945!#8pe4gQ4hQ4iQ4kQ4lQ4nQ4oQ4qQ4rQ4tQ!#eR$!#4qj!#:+F!#5=~!#5=H!#_I%Q5EQ4|Q5FQ!#^k&!#4m,!#J'$!s%+Q1!s%AnQ2`Q5K!#[~0!#^T7VO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO2S6!#^J%Q5X!s+$!#^1&6TO2S6X!#]X:6RO2S6YO3S6Z!sH'^!#]P3NQ5OO1O2S6[O3O3S6\!#]S$Q!#]N$!uC16Y!uL06QO2S6]Q5Z!sX+S6^!ux96UO2S6_!so'X!sC1PO2S6`!sC'Z!uG36]!#_n2!uq$a!s:']Q!#_\$S6b!#_c&!u8+!#_`&!s9$!#_d<!#_j0:!#_6%:O2S6cO4f4!#_f+f2!s_1!sO$9O2S6df:!sM-!#`A01!t685!se&8O2S6eO4S6ff3!s:&7O2O4!#;ZD!#ZN:!#^\V!#UQ$CO2S6gQ!#^b16h!#<@IzQ5m!#<5&qQ10Q6g!#Z]&{O2O3!s3'!vQ$i!#<S,S6j!#^`w!#c918Q1@O1S6k!{]%l!#Xx'm!snA6lQ2kQ2!sV'!#cCZQ!#bKJ5o!vg32lQ4OO3S6nQ6l!#b6d!#aK<<O6!uUDg01VgS6o!t@P!t=9=O6!#C+J!x4%qO2S6p!#C7$!#]FO!$bg>S6!s}$r!xN,!#ef\!$bgS8!s%Q!#dW-!s$YS6sO2S6t!|&$M!{j+!y%<>O6S6v!{]G!x8F!vC;!$gr$S6!uT+S6xO2S6y!sX78Q15Q5g!uK1zO2S6{O3S6|Q4NQ6p!#f@I!#iUa!tm&}O2S6}!#Je+4MQ6yO3S6~!tUJ!|]h?O6S70!wNG6~Q!vK$71!vK$2!{aa!yc%!ub,!tm:@O6S72!y`j!~o%2EO2S73Q!#mD&!#Ok'S74!t3a!y\$7!#6i&S75!su`6i!#<D/S76!zVD!#l|C!#lO,!#>29!x:W!z~,g!#Rv-4OQ62O3S77!xS'!sl@77Q2kQ71!yn+O6!#lP2!#l\R!#Sl$!#lL$!#lD$!#l<&y4__x7!s4$yi2z4__x!sZ%zi2{4__x!sb%{i2|5__x10!s5$|!s+$f!s+$gi2}4__p!#ma$}i2~4__p!tM%~i304__p5pB0130!#J2P3lQ!#m6'78!#m6%3!$P5'f:O2f5!#m631E!#m2$3f9!#YY%Q!#ms'6!#ms+4O2S79f;!#mv68O2f=O2Q2DQ1=f?!#W1%4f;O2Q6q!sy$!sR%6s!sn%:f@O!#WZ'Q6xQ6zO2S7;f!#n'$Q2I!sb$11Q1}Q1Gf7Q6x!sW$!t0%E!#RA&Gf8!s@$S7<!si$Q61!t<0Q7<O2fF!t:,f?!#oY$;!s7-1LO2f@O2!uj&?Q1EO3Q13f?!#oc'?!sF%!#Sa%f>Q1C!#Y\$?!#l$$7=!v`$Q7=!te&>!te$!tb$!vp%4!#p-O!#p^xy!s+$z!s+${!s+$|!#pv-!s+$!$Q,$~pB1130f0!w/+!$7b+!w6%>!wy&!vB%S7@!ya%Q7>O2S7A!#W&1Q1fp!$u$$O2!$ru0!xP%!$Fa'S7BQ2LQ3~Q68!s[,!$vs,!$d0+D!#rL169!sn+f@!#rA$f{f|p!#rE%1Jp+01N!#rO0B!#rT,!#[R$!#^B`!#Yv6!yB%6!$pI%6;Q7?!#Ys$!#^]~!#^]~!#^]~!#^]H!w,+6OQ6=O2S7C!vz$=!zj31gO2Q1h!};%O1e!s`&!sU+!#^F&!wQ%!#_B'!#qg6!#_N94!#H2NsO1!s$?S7D!#`1+1GQ7D!#Ea52EO1S7E!s\/FO2S7G!#``~!#``~!#``~!#``~!#``P!#=H6!#]W1!#_f&!#\_+^!s/'_Q!#^v$!#^?+7H!sf&7H!#\k-S7I!$=RE6Q5cO4f2Q!$=+&!#\Q,4O2f3!#\B-S7J!#[cY!#X~E!$5wh!sr%!#Y&'!#XGH!#ZO%!#QK&O8O8S7K!#X3Y!#Fd@sQ4NQ6i!#H^'LQ5kO7S7M!t<C7L!#J#`!#P3-!#Wz$zO2!#P;$7N!t]+O!#P>qv!#IkF7NQ6{!#Ik$!#Oxh!uG+!#Ox::O6O7O7S7P!#Oxe5t!#Om'!$iI+7Q!t$f6iQ5!v7&!$AP+7R!t$`4O!#Qf1S!#O4Y!vy:;O6S7T!wlB!$<=,!#Wo$7DO2!s1'FO2!#bI+!#O#5!#Ns^!#N:-!#N2$!#N&$!#7FB1Q1Ef2O2S7UQ38Q7U!#HD-S7V!#Lo+4!$<$$S7W!s7&5O2S7X!#F]%7<O2S7Y!#L'%;!#L'+9!#Gs%Z!#L'9ZO2f<O!tP$[!#KA%9!$<a'S7\!sN$6f:O2S7]Q11f8f9O2S7^Q1=fAQ13Q67Q!#>X$!#KH^!$<\O!#Jd-!#J^$7DQ1GQ69!#MA%_O2Q7@Q7AQ2L!#C0,!#IX3!#IU3fe!$<c+!#ID7GO!#F}$!#I:i7D!#I+/G!#I+~!#I+~!#I+~!#I+W!y#&<!y#&`!#SB%`!w&+S7aeQ7ae!wR1!#Sj%6=!wR2!#I,n!%^$45Q!%Z\C7b!#I,0b!t-$JO1S7cO2S7d!#Hi~!#Hi~!#Hi~!#Hi~!#Hic!#Gl,!#F|D!#DcD!#Cof!#C+D!#@fD!#@-D!#?ND!#>y[!#>^Ub!#>^+c!#>^~!#>^X7VQ7WQ7XQ7YQ7[Q7\Q7]Q!#<j1d!#<j~!#<jFbQ!#<_~!#<_qb!#<_/d!#<_~!#<_~!#<_~!#<_XbQ!#<T-!vw&S7eeQ7ee!wG1!#<T,d!#<TX1!$Pw$0O2S7fQ1VQ7ff0p,1SO3S7g!t<+g01WeS7!~Z$10f1O3S7i!$ET$3f2g01XBS7j!sD/k!#<6&1000i312ivpB113!#<H67fQ7gg01X_f1!#=4$=!#HN$!tH%ZBQ7i!#hN$7kg01[V!#HI,2X!sC-!#h}-!sJ%1Q7iQ!t[%!#=W`!%'e$!%%D$Q1!%'b&U!%,D/p!$^^0!$Rx%!%%4$!$Ru/W!#qa'!s[$!$P%%W!$Rh1!$Re%!s=%!%#F0s!xg%4s!$RU/!$RR%!%%2$!$RO5!$TR%7l!v8&l!$RO/!$RL%!sK%!$Qm+6?!$R?,!$R<%Z!sJ3Bp+01[!sL,!$R+&!$T,%7meQ7m!#@i~!#@i~!#@ij!x,+!$RS$!%X3$S7n!~K&n!x:&!$D[B!#Re?!s%5!$Dj96VO1O2!s<'!$D4&6_!$D%;SO2S7oO3S7pQ!$CX/S7q!#ce&!s/4!$Cm+!#d_'!$C6'!$Bz&7pQ!$BB+!sx&r!sf&!$D%'7r!$BU0!$B[C6e!${<1;O2f<!#dZ+S7s!$BV3!#eI&<!sY&<O2O4S7tf6Q6d!$BQ/5df3!s[27Q6cO4!$B=]!$ADKo!$AD<rO2O3Q5t!$=`ei!tTBh!$@I~!$@I4!$/N$!#_\%n!${K~!${K$!#g-$!$1],uQ6!$zrF!t99!#ekP!$6hCzQ4NQ!$?=E6uQ!$5m%!#aB9AO6S7v!$9;~!$9;,BO6S7w!#e,F!{4%7EO2S7x!$77&FO2S7!#fE%!$B1b!#hT%x!#hTACO6S7z!$9Nc!$>w$7y!t<'!#NtB!$>w`!#m_-7x!#mW%{!tJJ!xWhDO6S7|!#moG{!#mor{!xABE!#mo$!w$`!#q[/AO2S7}!$>f+o!w0J!v<G3!#mt'7}!s}ht!$>k/!y}aiQ2kQ5!tfioQ!#vs-!sr+!$?dm!$l9$!$?KO!#q9'!$?KB!#Wxey!s+$!%SY${!s+$|i325__x11pB0132i33!s5$2!s5$!$?6$!#XV6B0130i344__p6!s4$4i354__p7!s4$5i364__p!td$36!#E3_!$?_'4Q!$?_'<O2S7~f6!$?b6!#V/$f;!#Fx$80!$?e-7Q1GQ79f=O2S81!$?^49O2f?!#P&,fAQ11f6!$?Z,7:fBO2O2fC!$>{2f=f>O2S8!$@0&S8!&<6$1Q6s!t?%4!$>w+7;f?O2S8!%Zt$I!sF%6Q!$:\%Gf@!$@-%S87!t4&KQ!#s+'A!#s+$88!#s++S89O!#s/,88O2S8:fLO!$@7+A!#s/$!t8$;!s:+1LO2fBO2S8<!vB&AQ1EO3S8=Q13fA!$@@'AfB!t0'f?!tq&!tG$>!#Jy$8>fAO!$@$~!$@$%!s+%!$@-_32!s+$3pB!$@:>!s+$4!s+$5!s+$6f0!#^u%1!$?r6E!$?r37B!xY$!~L$10fqO3S8?Q!#Wi'!s6$@!wf%8@!$@T58?O2!$@K%!#O4$K!#Up%!t>'!#`K>!$@^%!%oj,8@!%2D%!sm&8?!$@e'of~p+01@p!#`f&Mp+01Qp+02=p+02Ap+02Ep+02Ip+02JO!#]N$!#`uj!v@'fO!%4:,@!tt%!y{%A!y{&A!v],fO3O!#aF~!#aF~!#aF~!#aFW!wH'2O3S8B!wK+!&1j%S8C!wN&D!wN&D!wN,!sY$E!wQ%S8FeQ8F!#ax,!ss%8C!%4K$8!%TS%8GQ!sY'ei372S!uP$37i383HivpB013!#92$!%4o%!s+$!#bJ@1GQ4R!t5&HQ!$zZ0f0g01\fS8IO2!%4[-Q!%5D'HO!sN+^=S8J!tk$!#wJ8!%4}-!$Hn-8HQ8IO2S8K!#xL/8HQ8JO2S8L!sx0!#x8f!#^%E6>Q6@Q6AQ6CQ6DQ6FQ6GQ6HQ6IQ6JQ!%1t$!#^M~!#^M~!#^M?!%1L$4|!#^$HQ1!s%G!#\]CX!#^&27o!#^&'!#\z'!$Bv'!#^f%R!#^a+!$B~&6[Q5`!#\q+S8M!#]R/!tX4!t%/]!sM=!tv47o!u#36Y!#`'+ZQ!tF,!$z6R7t!$yr=6c!#^d-!#^84!$yD$!sn%sf7!$Dk-O!#^8C!$w4[6!$?MA!%T:'!$w%%8N!$vW~!$vW@6nQ8N!#]4d6mQ70!#_=~!#_=$p!#b',r!$xRj72!#Vhr7!$E>G6pQ7xO3S8O!#[kl!$rN+!sS@!tA%!$CK'!#[zjx!#SeI5!#[zl6p!#[z$8P!tJJ!x8R!#a8G8P!#[_q!uD,!#`_H!$rDD!$qoD!$qBD!$px[!#_EB!#Wh%!x?%3!${2+6wO1S8Q!$0oA!#X'~!#X'$pB013!#WqG!s+$!t:$35!#WPe3Q1GQ7~!$p&1f=Q!#W406Q!#W&31Ef<!$mS%!sM+<!#}_'f5O2f>!$p?6:!#W8+!#Vu$84Q11Q82f;!#FH$Q85Q86Q!#VM'JQ!#V0&8:fK!sH%;Q8<Q8=Q11f@fA!sD$fQ!#U2$!uG$=Q8!&2<%!#U;~!#U;~!#U;?!$n[-4R!#L_%RQ14Q1@!#>/$S!$5R-!$mo$4!&[i&68O2!$m}%4x!$n$-!#TQC!$n104Rf@f5f^!$n/NGO!#PL$!#T>i8S!$65-1GQ8R!xh+!#Su~!#Su~!#Su~!#SuS!vq&IO2!$6E-!s<&!#Q1'S8TeQ8T!#SS-K!$6M-!#P_&e!%N\F!&2x+!sL$!s4-O6O!uM%`i393SP!w:$39i3:2H3!s2$:i3;2H0!s2$;i3<1!wK$3<pB012x!s+$w!$5k$n21010!s#$12!s/&!sR%i3=4FKB!s4%=i3>4VSZ!#6v$>i3?4INF!s4%?!sp'0!sp60!sp$@3cf!s3%@!sS%i3A1x!sX113A!tJ-B2A!u&%Bi3C2A!y=$3Ci3D4VLO!z5$3Di3E3VAB!s~$Ei3F3VIM!s3$F!t`EG2RV!s2$G!sR+1!sR;H3UZ!#k5$H!sSEI3UZ!#:`$I!w$+!sS<J5VLOC!s5%J!t&EK3FKA!s3$K!sSEL3FKR!s3$L!sSEM3TOP!s3$M!sSEN3IN!w<%N!sSEO4FR!#=i%O!sTEP4AB4!#nP$P!sTEQ3A!xm&Q!sSER3ALS!s3$R!sSES3ALO!s3$S!sSET3A!uX&T!sS?!{?%U2H!sR%Ui3V2H!yn%!zI$27o").
Qed.

    (* ---------------------------------------------------------------- *)
    (** the conjuncts of the invariant                                  *)
    (* ---------------------------------------------------------------- *)
    Lemma arena_chain_frame_armA : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        exact (warmA_disjoint_hdr (b', A, sz) (SUB _ (or_introl eq_refl)) ltac:(unfold ab3_size; cbn; lia)).
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma AHEAP_frame_armA : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'.
    Proof.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X0.
      (* Orig/ r3: either footprint's piece is one of the six, a piece of the locals and V, or of the locals' shadow *)
      assert (X : warm_baseA F S (l, h)
                  \/ (ac_fr F + A_FK_LOC <= l /\ h <= V_A F + A_V_SIZE)
                  \/ (shadow_of (ac_fr F) + A_FK_LSH_LO <= l /\ h <= shadow_of (ac_fr F) + A_FK_LSH_HI)).
      { revert X0. generalize loc. intros [|] X0; cbv beta iota delta [warm_bodyA] in X0; [exact X0| left; exact X0]. }
      clear X0. cbv beta iota delta [warm_baseA] in X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [[X|[X|[X|[X|[X|X]]]]]|[X|X]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb.
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
      - (* Orig/ r3: a piece of the locals and V: inside the fake frame's block, as V's piece is *)
        left. right. right. exists cf0, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0).
        split; [exact (In_LBa_fk _ _ _ _ INF0)|]. nums. lia.
      - (* Orig/ r1: the locals' shadow: the shadow of a range inside the fake frame's block *)
        right. right. right. right.
        exists cf0, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0).
        split; [exact (In_LBa_fk _ _ _ _ INF0)|].
        pose proof (proj2 lsh_bounds) as LS2. rewrite !shadow_of_div in X.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. nums. lia.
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
        pose proof (VL_apart_blk b Hb) as VB. unfold A_V_SIZE in VB.   (* Orig/ r1: a block's byte is no local *)
        apply warmA_outside_shadow;
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frame_armA : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      (* zlib 1.4,         ABase.AIMG_HI ([a1115]) is no longer AddrA.img_hi ([a1115]); the bound the two uses
         below need is a + 1 <= ATOP, which either gives *)
      (*           r2 (          ): the 11-15 literal image top is the r2 symbol AddrA.img_hi (= ABase.AIMG_HI on r2) *)
      assert (Ha : 0 <= a < AddrA.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply warmA_outside_shadow; [lia| lia| left; nums; lia].   (* Orig/ r1: an image byte lies below the fake frame *)
    Qed.

    Lemma rt_cells_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwt H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      #[local] Ltac clt H := eapply cell_munchA; [exact MU| apply warmA_disjoint_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwt S1| rwt S2]|]. split; [rwt U1|]. split; [rwt U2|].
      split; [split; [clt M1| split; [clt M2| split; [clt M3| clt M4]]]|]. split; [rwt L1| rwt L2].
    Qed.

    Lemma aef_cells_frame_armA : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - (*           r2 speed (    ): the size of the 4096-byte cell is set to 4096 first; cbn over [CB 4096 _] took 8 s user *)
        exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end.
        apply warmA_disjoint_img; cbn; lia.
    Qed.

    Lemma astdout_ptr_cells_frame_armA : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
    Qed.

    Lemma errno_frame_armA : forall errv, rw_cells psegs m RERRNO_A [C4 errv] -> rw_cells psegs m' RERRNO_A [C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia]. Qed.

    Lemma rauxv_ok_frame_armA : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.
      (* RTlsA ed.2 (   ): rauxv_okA's witnesses are av vs r rnd *)
      intros (av & vs & r & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, vs, r, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply warmA_disjoint_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply warmA_disjoint_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply warmA_disjoint_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frame_armA : forall b A bs, In b (ac_lb F ++ lib_arenaA LA ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply warmA_disjoint_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma shz0_V_frame_armA : shz0 psegs m (V_A F) A_V_SIZE -> shz0 psegs m' (V_A F) A_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length. exact warmA_disjoint_Vsh.
    Qed.

    (** r6: a range in the low shadow's first 16 MiB (the image's shadow): untouched *)
    (** Orig/ r1: the bound is THE IMAGE's shadow, SHB + [a1115] = the shadow of ABase.AIMG_HI [a1115] (it was the
        first 16 MiB): the fake frame, whose locals' shadow is a piece of the footprint now, lies at or above the
        image's end, and nothing says it lies above 128 MiB. The two users (stdout's buffer, the spine's strings) are
        image ranges *)
    (*           r2 (          ), STATEMENT CHANGE: the 11-15 bound SHB +         is the low-memory shadow's extent (a SIZE,
       about the 11-15 image top / 8); the relabel mapped that number to AddrA.f_alloc_slot + 0x3fc by coincidence. On r2
       the bound is the r2 image top's shadow extent, AddrA.img_hi / 8. *)
    Lemma warmA_disjoint_lowsh : forall A n, SHB <= A -> A + n <= SHB + AddrA.img_hi / 8 -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. afacts. pose proof stk_sh_bounds as (SB1 & SB2). pose proof (div8_bounds ATOP).
      eapply warmGA_disjoint; [exact WA| left; nums; lia| left; nums; lia| | right; nums; lia| right; nums; lia| |].
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + pose proof (FKA _ INF) as FK.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** r6: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) ride through: ashenv's and the
        canary's cells are image cells clear of the FILE and its buffer; stdout's clean buffer and the strings' shadow
        lie in the image's shadow; the strings' bytes are image bytes; the windows' writability rides by wmono *)
    Lemma penvA_m_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply warmA_disjoint_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard];
          apply warmA_disjoint_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        apply warmA_disjoint_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply warmA_disjoint_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply warmA_disjoint_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    (** Orig/ r3: for a footprint as it was, the shadow of ANY app byte below ATOP is untouched (the statement
        [warmA_outside_shadow] had before the locals' premise) *)
    Lemma warmA_outside_shadow0 : loc = false -> forall a, 0 <= a -> a + 1 <= ATOP -> outside W (shadow_of a).
    Proof.
      intros LOC a H1 H2. pose proof WA as WA0. rewrite LOC in WA0.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds ATOP). pose proof (div8_bounds (ac_sp F)).
      eapply warmA_outside; [exact WA0| left| left| | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB, HIGHMEM_LO in *. lia.
      - unfold SHB in *. lia.
      - nums. lia.
      - unfold SHB. lia.
      - unfold SHB. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
    Qed.

    (** [presFA F (winVA F)]: the action boundary's preservation, for a footprint AS IT WAS (the proof as before) *)
    Lemma presF_armA_core : loc = false -> presFA AI F (winVA F) m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#-erp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g009=S10g01RlS11p,3locg01dmS12O3p,2WAg01eMS13!sC%p,1Fp,1Wp,1SO4g011BS14Q!sb'Q11Q13f0!sM1i20!sb$B0120f0Q12f1O6Q13Q12!sw3000S15g008bS16g000NS17g000jS18f0O2g001HS19f0g00@aS1:g00;FS1;g00;dS1<g00<IS1=O1O1S1>Q1;Q1<!s%4!sE&?O1S1@O1S1AO1S1BO1S1CO1S1DO2S1EO2O2S1Fg01f_p,2rcp,2AIp,!s9$h1S1Gp,1FO1f1O5g01i@Q!vn$i[g01j=g01dOS1HQ1@!t<%IO1S1Jp,2m'g01j`S1Kf2O1O1p,1mQ!s3'O3g017oS1LQ10Q1Jg01k^S1Mg01l[S1N!sS/3g01NBS1OQ!t'%PO3O1S1QQ!sc'Q1MQ1N!tA$Q1Kf3O1O3Q!sM%pB1000p,2MU!su&g00kRS1RQ15f2Q15g01`hS1Sp,1Wf0O2i211z!x7$1p,3AOKg007N!v7&1FO2Q16!tE$5g009WS1Tg00:7S1U!vE%!wR$!w&$VO2S1WQ18O3S1X!s]$7g001dS1Yg002AS1Z!s~$!s[&!x/5C!vI$1S1[O1S1\!s2%]O1S1^!y<$<nS1_!tE%O2S1`!t2%Q1YQ!s='g00>=O2Q!tl'O2S1a!sM'U!sJ+?RS1b!sH,c!sH'!s:&Q1:Q!y|$g00A>S1dQ!s%,!y~,eO1S1f!s2%gO1S1hO2S1iO2S1j!vS+Q!vN$3`S1k!t&'!vF$l!vF&mQ!{z$AcS1ng00B:S1oQ1og00BZQ15O2!s'$S1pg00C`!u7+E0S1q!u7&3S1r!w4+F?!u^+!t8$g00F\g00GoS1s!sW&!uj$t!tG%I=S1u!w\$g00JNQ!sK,S1v!vx$vg00KbO2O3S1w!s[%M;S1xQ1nQ1x!}j$NPS1y!t\,zQ!sy,O_S1{f1O1!sr$!s0$g00Q3S1|f!tX&}O3!zu%i221bpB1122S1~!t9%RGS2!vf%5!uZ$nQ1xg00RaS21g00T6S22f0O1Q!v~'g00UKS23f0!{}%!tf+!y@%g00VfS24g00X7S25O2S26Q!sU&2O2S27i231!#51$3S28O2S29!tI%g00YIS2:Q15!t6$YiS2;!|#%ZIS2<Q!s4$!u_$!{E2!yQ+!s//<Q!yo0@O1S2!yq$!s$?!t%1!sl+!zQ%2>O1S2?!s2%@!sW$2g00[`S2A!u'$O3O3g00\@!xV/2BO3S2C!v}&!uU&!uB&2<Q!sa+Q!sO%D!w_%]Qg006AS2E!z+&!vj%F!|Y'!~?8!s%8!v%2!s;$!u@%GO1S2H!uq'S2IO!v:@S2JQ!t]'O2S2K!~~,!tt2L!~I+!v?$^bQ!|'02MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[Q!#6e%4O2f0Q1XQ2[!ta$`Q2Z!sB'8!sB%!s9%6Q1aQ2Y!sB'<!sB%!s9%6Q1cQ2X!sB'@!sB%!s9%6Q1jQ2W!sB'D!sB%!s9%6Q1mQ2V!sB'H!sB%!s9%6Q1rQ2U!sB'L!sB%!s9%6Q1tQ2T!sB'P!sB%!s9%6Q1wQ2S!sB'T!sB%!s9%6Q1~Q2R!sB'X!sB%!s9%6Q29Q2Q!sB'\!sB$!s9&6Q2CQ2P!sB'`!sB%!s9%6Q2DQ2O!sB'd!sB%!s9%6Q2FQ2N!sB'h!sB%!s9%6Q2KQ2M!sB'l!sB%KQ2Mg00dAS2\Q29!#8j-!#3M'O2S2]fA!|=$3FS2^!tu$]!yE$d[!#:e'!{OP!s%Ad!s%:!sA>!s%5!~f&_O1S2`!|4;a!s1,b!sJ9!s$GS2cQ!#=g'O2S2dg00ec!v9/!#>,A!s%V!uq=2aO1S2e!u-E!s$B2S2ffD!x\$0Q15Q28!yT't!{0%5Q27Q!#:%&Q21Q22!#:~$!#=w&23f1!#9r1S2gQ17Q!#9`$!t4&h!s~'x!s~%!su-3!su23!su4i!su,4!su%jfQ!sd&5!sd25!sY%kf1O2!#=0&Q1{Q2kO1S2lQ1YQ2lQ1|!s7$O2O3S2mg00fk!#6=+1Yg00hVS2ng00ibS2o!xK2@O1S2pO2S2qO2!s8$[O1S2rO2S2sg00aBS2t!#C/-Q1^O2S2uO1S2vO2S2w!uH$t!#C@+1S2xg00j?S2yO2S2z!#Ea$2wQ2z!vY'~!~/%!s9$2^!t~$!#Cq/p+01BO2Q19!s0$Q1iO2O2Q1L!sN&!#8e&!sN32LO2O2O1O2Q2^!xw$p!s%$!xd%pf0Q!#B\,2{!st%g01mcS2|f0!sw%C!sw+C!w&$!s?$g01o5S2}!#?V$S2~!t7$2pB0122!t=,x!s%$6Q1z!uK-{!t$:!s?%Q1|!s{&30!u\=!sa/!u\'S31!tR316g020GS32g021]!#M>+O2S33!vM+L!w<'!#5^7!}W/!s8+!sA/!s2$2HO1S34!}OD1O1S35!x@4!#3`:!tH2!s>1!t=K6O!v-+!uZF!#4?1@!t+C7!uC4YQ37!#Ch52_O1S38!sb/9O2S3:!tmJ!s/2!sA$!#B'C3;!tm7;!t4$\O1S3<O2S3=!z%%!{f%235S3>!s]7!#Ta$?!z]%?!{Z%!|q,!#IW,!uC,!}y&f0!sq$f0!}s$S3@!sW&!|02!|,'!#5;$9f1Q!{l%!{=,O2S3A!sR$!{~3!t1,!{x,B!#N}$!|7&t!#Jl$O2O2i242a'!s{$4!u<'!#4=%!|n&p+01@!}m-U!}49!#4:%31!v^&!sS4D!sS+D!#4g?!sN/!u7,C!tc-EO2S3Df0!t36F!sc+F!t3@G!sN+G!t3-Eg024DS3Fp!#[;,p+01Hp+01Ig01WKS3G!s`&HQ2uO2!tP3HO2g0137S3H!#9H'6Q2dQ2fO2S3Ig0155S3JQ1>Q1hO2S3KQ19Q18Q1>O2S3L!sw$8!sB$!s?'iO2!#Pa$S3M!s/'N!sN'!s\$Og015]S3Pg0169S3Q!t,%f1O3pB0000i252Ha!xV$5S3RQ3OQ3P!si'!zH$S!#Yc%B1!sI$Tg016]S3U!#T/0S3V!s\'!#W:+3W!s:'!sH$X!s4'WO2S3Y!s~+!u-$Zg014DS3[!#<a,2pO2S3\!s]'!#Bd+!s8&!sF%]!s4'q!v,'!sz'^Q!vn&DO2S3_Q!vc,D!vc,E!vc,`!s/'a!u~&!vN&D!vN,!vH'b!vH1!z9$c!vH1dQ3UQ!#X^03e!sW'!#HN'Q!v5,lO2S3f!u91gg017NS3h!v54i!#^g&5Q2p!#Y]$3jO1S3k!#Z1&!#@I+Yg00mGS3lQ2p!vF$S3mQ1T!sz4nO2!#WL&S3og018HS3p!sM4q!vZ&!s4%!#Z4%Q18Q3nO2S3sQ19Q3n!sE$O2S3t!sx'ug018oS3v!sx4wQ19!u=&2S3!#5H$!s7$3n!x\%3n!sB$!wr,yg019VS3z!sr4{Q3j!v7'q!v7$!sZ'|g01:<S3}!sZ4~!sZ,3n!z$-!sa'40g01:bS41g01;>S42!si343eS44Q43Q3h!xd245!wq,1V!wq%46O1S47!s<'!sV+YQ3lQ1VQ2o!sk38O2!y9$!tb,9Q3p!sL3:!{='!s4$;Q16Q3f!s:$l!s:$O2S4<!sg'=Q3v!sg3>!sS$!tt$2S4?!wP&1V!tJ$!xU$l!wP14@Q3z!sl3AQ4!#aP&48!wJ/4BQ3}!sT3C!sT,1l!|&,!sZ+DQ41Q42!s]3EeS4FQ4E!w8$!#4;/4GQ!vz,U!vz7!sU1HO2Q1W!vz/I!vz$!sL1JQ!vo&Y!v1$W!vo+K!s\'L!vo$!s\1MQ!vd0W!vd&W!vd2N!vd$!sa1O!vd-H!vd0P!vd$!sT1Q!vd-W!#7,+!sZ+R!vd'!s]1SeS4TQ4Sf4g01<IS4Ug01<cS4Vg01=IS4W!yf'O2Q4;eS4XO1S4YQ4Kf;Q!s3%ZQ4<fBQ4UQ4VQ!sW%!~[%Q3reS4[O1S4\Q3tf3Q3PQ3OfHf0f1O2i261!#9s$6S4]Q3OQ3cpB1!s5$^fI!sw01>!sw%LeS4_O1S4`Q3`f6!sw&O!sw%!sr'!#7g$S!sr'bfPQ!s[%cQ3Mp-!#Bh&2Ag01=jS4dO1Q2:Q4dO1g01E8S4e!#m[$EVS4fQ15f!xW$gf1g01F4S4h!#ad$4g01FRS4i!#d[%1G0S4jg01GTS4k!s;'H?S4lg01H^S4mQ4mg01I>S4ng01I^S4oQ!sQ&Q4lQ!sG$Q!sB$JBS4p!sB;fS4q!tq%L[S4r!uG$=O2S4sg01L4S4tQ!s<&!#l9%2S4u!t~$M>S4vO7S4wg01M^S4x!t27f4O6O7Q1OQ4mO1Q4wO8g01QX!sR,nO2S4yg01R:f0f2Q4UQ11g01SLS4zO2!zI$!s6$lf0f!yS$zO3dg01TX!tf$8f1O3O4S4{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!x[$:i2;4__x!xi%;i2<4__p!sB%<S4|!x[,16Q17!y=%!t]$17f1f2!#>r,12:!s+$;!s+$<S4}f0!#CZ%l!#AC$4~!s3&!#I+&UO4i2=7__arith!tm$=i2>7__sat54!s7$>i2?!s7&3!s7$?i2@2z!sT%@i2A!sC&0!s7$Ai2B!s7%49!s7$B!sN'C2H!sf%Ci2D2H!sD%Di2E3H15!s3$EQ1!#EK0bO2ei2F3H1!sT%Fi2G3H18!s3$Gi2H3H17!s3$Hi2I3H16!s3$I!st%i2J3H1!u;%Ji2K3H1!tO%Ki2L3H12!s3$Li2M3H11!s3$Mi2N3H1!uA%N!tp'O2H!tA%Oi2P2H!t@%Pi2Q2H!t?%Qi2R2H!u;%Ri2S2H!tD%S!s+$Ci2T2H!sz%Ti2U!v=&!sy%U!s+$!vC%Ai2V!vk&!t]%Vi2W!s7&!t{%W!s+$?!s+$>i2X1H!s1$XO3Q!#I6-v!#7K$2x!#I0%Q1R!yX$Y!#92/2pO2S50Q2nO2S51!sH$7f0p+01I!#49%1g00l0S5!#wQ,1!#Ae%!#Bk$50O2S53!#G\,Q19!#:R/53!#6J%O2Q!#JZ+3IQ3KQ3NQ3RQ3TQ3VQ3ZQ3[!tk34Q3WQ!#GH'50!#GH155Q3\Q3^Q3_Q3aQ3bQ3dQ3eQ3g!#<B/!sr%6Q!#E1+!tn11T!sR37!#<:,58!#<:/!sG%9Q!#Df-57!un%57!sE&:O2S5;!sg'<!#<E/!sH%=Q!#DU-!sg%7Q57!#<E05>!#<E/!sa%?!#Cs+50!#<E-5@!#<E/!sT%A!sT-7!#<E45B!#<E2!s]%CeS5DQ5CQ3iQ3oQ3qQ3uQ3wQ3yQ3{Q3|Q3~Q40Q!#Da$45Q49Q4:Q4=Q4>Q4@Q4AQ4BQ4CQ4DQ!#@s$4GQ4IQ4JQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4TQ4SQ4YQ4KQ4ZQ4<Q!#<_$IQ4[O1S5EQ5;f4Q3PQ4aQ4^Q4cQ3`f7!#<+%W!#<+-Q4bfXQ4_O1!#;r$!s%5!#6O&!s%42;Q4dg01>VS5Fg01?BS5G!#:D$?kS5H!s1%@TS5IQ!s%@g01A3S5JO1O1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO2S5UQ!tF'AR!s-%B!#za$1B\!#;U%Q!t]$Q5SO2S5VO3!sX+C:S5W!s1&cS5!#:K$;Q2_O1O2S5Y!s_'OO2S5Z!s_'Q!sZ$Q!sE,LO2S5[!sE<KO2S5\!sE3!t;$!yW%]!sP'IQ!u~$2S5^O3S5_!sR'!sG+JO2S5`O3O3S5aO3!s$'g01DLS5bO2S5c!wa%Q!s/0AQ4d!#{s$O3!#A4&Q4eQ15!s+'fQ15f4O2S5df2!s5&5O2S5eO4f!sR2!sX-8O2S5ff8Q!#A]'f8!sA&7O2S5gO4f3!s7&6O2S5hO4O4Q!#A|%Q4j!#?w6Q!#A^8Q!#AY8Q!#AT&KQS5iQ15!#L?$5jQ!#AO'2=O2S5kO4Q4vO7Q!#A=9:O6S5l!#A@-!tl:j!#C09NdS5m!u0TQ!u'%!xy%ng01OHS5oQ5j!t}&O6S5p!tb,!sp?!#D5%!#v5%2S5qQ5og01PRS5r!vC%Q5S5s!tD$nQ4sO3Q5kO3!t8'8!uqDo!uU\cO2S5t!wZ->O2S5u!tI&S5v!w];;O6S5w!w]Dg01VgS5x!u-P!t@9<O6S5y!uLBr!w7-?O2S5z!uO'!s4${O3Q4t!us&!#x|I!#z[>S5|O2S5}!wq'7!wR^!#z[Sd!s%R<Q1]O1S5~!uF=!s$IS60O2S61!vi$z!yB'62!x$;=O6S63!v=$!{0C!xKE!vK;!$#n0S64O2S6!sU8!#qc-eO1S66O1S67!se18O2S69O3S6:!u]${!#4U&!u8B5v!uZa!}M%JO2S6;!tG$!uk%zQ65O3S6<!tUK!}$g>O6S6=!w[G6<Q69!|jV!s%+!$&0DS6>O2S6?!|ya!zs%!ve,!up:?O6S6@!zpj!#4/%_O2S6A!v>9!}J/S6BO2S6CO3S6D!vp$q!xcJ!|LGu!tO'^O2S6E!wz%6A!}{+F!#9cwqQ4tQ4u!w<B@O6S6G!u^/!v{FsQ6?!u<%!t-+O8!s$7Q4yQ4{pB212!#R_$!#Qv$9!#Wl$!#Wd&Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$]i2^4__x8!s4$^!#XX$i2_4__p!#IY$_i2`4__p!t6%`i2a4__p!t6%ai2b4__p!t6%bi2c4__p!t6%ci2d4__p!t6%d!#J:P!#OS&f7O2f8O2Q3jg01U7S6H!#Ma%6I!#M~$f4!#f&%2pf2O2f9!#P[+!#wY&cf6O2S6Jf;!#~X&f=!t,$Yf6f9O2Q5|O!#}H'Q60f6O2f!#aw$!sL$Q64Q!#6b$Kf:!#UC%cf9O2S6L!s3$JQ1Yf9Q64O!$#b'fC!sb&1Yf:!s@$S6M!sl$Q6>!t<0Q6MO2fD!t=,f=Q6BO2!t9'!s7$1^!ta%!#]-%<f;O2fH!sG+;!s{$S6Nf<!#Tc0!s+\!#]u0Y!s+$Z!s+$[!s+$\!s+$]!s+$^!#^A$!s+$_!s+$`!s+$a!s+$!$KD$!#f$$d!#^b&25Q1i!v~+1Y!#kt+!vI%O!w7&P!#_1$6Q!#UR%6OO2S6R!s^'!$78,n!#X]$!#xE02J!#v;,S6SQ2fQ5:Q57!sX&!$69,!#uV+!#mN'!#^Z+25Q50f7fRf[fhfifsfvfzp+01gp+01kf^OJ!}V$=i2e!#\1%!#]6$e!#\'$!s+$@!#\e$!#\q,!s8%!#]N$!#^>$Ii2f3H2!#\n$f!u]&50!xM&Tp+01jO2ei2g3H2!#^M$gi2h3H2!t>%hi2i3H2!#^O$ii2j3H2!#_m$j!sy%i2k3H2!#^/$ki2l3H2!#^j$l!s+$F!s+$G!s+$!#^+$!#`m%!s+$!u[%K!s+$L!s+$M!s+$!#`J%!s+$O!s+$P!s+$Q!s+$R!s+$!#`+%!s+$!#_m/!s+$V!s+$!#_W/!s+$!v^%T!|8$T!#^j%S6UeQ6UeQ17Q51!s;&!sO%XQ2xg011^S6V!#_',S6WO6O3f0!#^RC!#]v:!#Z5~!#Z5C3Q3PQ4]Q4^Q!#o-,4aQ4bQ!#nb&!#6N5!#Tj%F!#V3&!#UV$MO2S6X!s:'[!s/'\!s/'^Q5`O3S6Y!#UA%5bO2!#UT+S6Z!#US8!#Tj$!#UN'3O2S6[!#UN-!sG&4Q5dO4O4S6\!#TqY!#OM<6O6O7S6]!#Fu~15Q!#@w$!#=W'S6^!suC!#@7x4u!tV$s!tV+_!v7;7O6S6`O7S6a!tW+!#Ve:!#HCO8O6S6b!tuBsg01UTS6c!#M'/37O2!s1'9O2!#V@'S6dO7O6!#AAP!#A9$!#A1$!#@Q$!#@I$!#@A$!#?U9!#>[&2O2S6ef4O2S6f!s:&!z~$g!#<L%5Q!#Fd$h!s=%i!s=+1^O2!#?B$!$b{$7f5f4!#?j$S6kQ16f;Q19f5Q!$?<%!#@K&!#<l]!#<T/f0Q17Q!$A&$lO2Q4~Q2f!#:r7!#:i+1lfSfjp+01^p+01bfUO<!vo$=!#6u,!#7%$!#:O:!#7k$!#8=$E!$:y+!tV%bO!$:s&b!um&O1!#7C$!#9R~!#9R+T!s+$!#9XLX!#8b~!#8b~!#8bW!#7e,!#7#D!#6Hf!#5sf!#4d[!#4IDQ!#4D2;O2S6l!s4'<O2O3S6m!#4J'n!#4J~!#4J+6fQ6gQ6iQ6jQ!#3O0=!#3O~;!#3O~!#3OM;!#3O3=!#3O~!#3Oj1o!x,%O2S6oQ1nQ6of0p,1SO3S6pg01X_f1f0O2S6qQ!$NV,g01ZBS6rg01WeS6s!sl%f1O3S6tO2!sH%XBS6u!s@/vg01[VS6w!#P\,2yQ!sX&Q6!$A-,!#~O%17Q6tQ6vO2O2S6x!#5O~!#5O~!#5OJ!#VdA!#GE2Z!s/&!#GC-6YO3S6yO3O3S6z!#G2%!#G}7NO2S6{Q6z!#GY3!#v,:!#Gd55Q5gO4S6|f3!#ud,1!s2-7!s^05hf7!sC,S6}f2!#H,%!#H&C!#7v9!#t&[1VO2S6~Q!#s}170!#^^Iz!s`$!#70$!{g$6~!#bj&HO2O3S71Q6AO3S72!#^w'!#a4w!#sf,1@O2S7!#Eo'74!#G,:9O6S75O7S76!tbZ!#iyP5l!#cIF!#rHE5w!soG!uy+!sq$5y!#f[D74!#Mx_!#up/dQ1?O1S77O2S78Q6CO3S79!#r,/!t;f73Q6EO3S7:!uh$8!xc+;!#P:`A!{x0S7<!zsxz!#QH07=Q63!v5-!#AlQ=!#Q-C6c!#lW+S7>!#AK0!#AQ][!s+$\!s+$]!#Ac5B012!$I9$b!s+$c!#8;J46!#Aj'S7?!#g`%3!$Nd'f!ys$@f4!#gc65O2S7Af8!#<T$!#f\$:Q17f3!#g_+f;!s7$f6!#<Y$f<!#b^%c!t$%B!#PA%9!#PX$7Cf6!#f:'9!#oE$7Df:O2S7E!tk&9!$Ti$7!%+'%f9!sp%GfB!t?%DQ19f8f9O2S7H!#DAN!#DSN!#fj4!#fdA!#Dw$!#@Q'VO3S7Ip+01o!#CT'o!#fx'7IQ!#@a'!sP$J!vT&yQ7I!#@>%r!s1%2fQ4H!#Eg7!$Q3+Q7J!t-$f?fSfTfmp+01ap+01ep+01ifXO!#DO$!#Evc!uU+LO3!t-$!uR+e!uG,L!$iQ$!#F2~!#F2ei2m2S!s>%mi2n3Hiv!|g$ni2o2!s2&oO;i2p2H!#rm$pi2q2H!$La$q!#FM$n20010!s#$12!s/&!sF$Xf0O1!$x<2!$x%&Q!$w|+!$k4/!$wdW!sh/!$wQ%3C!sm316Q32Q!$vi$CO!$vi0!$u\$!$mb-!$tW2!#X,$!sH0!$s21!#K~$!sH0!$r%,Q!$q|$!sE0!$ql>!$pg$!$pC-D!$pC/!uP$!$p=+!w+EE!tH+E!w+Z!sh/!${W>!t80!$~5'!wS=D!wS8!xB0!wS8!sH0!wS8!sH0!wS5!sE0!wSQE!wS<Q3Df0!wSC!$s&-!wS5!sbA!$s>/!sb0!$tN,GO2S7Kf0!sm=I!sm+I!sm+!sK$nQ1pf1!%&m,!sa,1!sa%J!sa+JQ!%&e$1O1Q2}!%0V$!so%!tX+KO2S7L!%0]%pf3!t#84!t#%M!t#+M!t#&4!t#%4!t#'g025]S7M!uN$!so&g026;S7NQ1pp,2LAp,3LBLO3S7Of5Q2\!tH&5!tH0!s9&7OO3f1O3O5!s9,N!t'/!sH$O3g026X!%?y'p,3RNGg0285p,1sO1p,1F!tJ-p,1mf6p,2HPf0O:!u^$!%2D%2|f6!$R'$!s0&2}f6O1O2S7P!v0+1;Q1=!sB-Q17Q7P!#U$4!s}07!s}+7!sa%7!s}%Q!s}77!s}+Q!s}1!x$-QO2S7Rf0!t3/9!t3+9!so%9!s]$!t06:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!#}y-!ty+U!%7W$!sl0=!sl1>!s<%>!sl3g0299!sn'X!sg'!s3$g02:Gf?!s?0Q!z:1!yD%g02<7!xn$!y2$!z<&Sf?!z<,?!z<5?Q7SO3f;!z<$!#Z+~!#Z+~!#Z+@Q4|Q!$ca+2<!wR&c!wR%!xo&!s@%!s=%f^O!$$L$!#C,Lq!s+$!#AP$K!#3V%Y!$'>$2!#~X&!#BR|!$g]$!tR%!#n;~!#n;~!#n;u!#N:+!#^H%!#^D2gf1Q6[O!$T8[!#Z%85O6!#lbL4uQ5qO3S7T!#Xx+!#]EH!$<}&!$@o+!$RM$7UO3S7VQ4tQ!s{,!#RjR<!#Q}06f3!%6k%Y!$mZ$!#62$7!s6$!tJ,Q1Yf2f!#?t%!#O@=<!#5~$!||%!}0$O2!}B&!s;/f^O!$2q$!}>^1Y!}:$!v>/W!~_&Y!~_%Y!~_%!}Z~!}Zf!{#4!#eH$!zw,!yA@j!x{$U!#]A&!xy:!vM$8!vH,f!$6T$=O7!#8g~!#8g~!#8gB!~x7f!#oD$2S7X!v|,!$/AVs!$/A/!~pG7V!#d\,!}e?!}J%!$x+$!%A>+Yf0!x',!}:&12:f0!|p%!$;w$!|Y\6Q17!|Y$!#:r%!#<<%2Q7W!|M~!|MiO6i2r2R!$Iu$ri2s2R!#Kt$s!#V<Bi2t2R!#Vh$t!sR?!#Wo$u3Hb!u[%ui2v2Hr!s_$vi2w2H!#ad$w!t?C!#M[$!sL%i2x1x!sQ112x!#X$7!#S;@!#OP-!#S;>!#Ox/!#S;EEO!#S;6!#TQ/!#S;7!sH0!#S;7!sH0!#S;4!sE0!#S;PF!#S;<!vjH!#RX-!#[,&E!vC?F!vC8!wY0!vC8!sH0!vC8!sH0!vC5!sE0!vCQG!vC:Q7K!#VV%!vCAH!tI+H!z/@!sN/!z/9!t9D!#VA-!t9?!#Vi/!t94!#O,,IO2S7Yf0!tD@K!st+K!tD@!sN/!tD/!sQ$nQ1xf1!%`O-7Z!t;0!#X9%L!sk+LQ1}!t;=!sN/!%]A,!uQ,M!%b1+f!%ao/7[!tF0!#XX%O!sv+OQ!%\>$4O1Q1|!%b:%7\!tY=!sa/!tY/!t3-5!sP%P!sP+P!t3&5!t3%5!t3%]!t3=!sa/!t3'Q!#V'$!t3'7!sP%R!sP+R!t3&7!t3%7!#;r&!t09S!s^+S!t0+fif9f5O!%db-!#W8&!s0'|!#W8'5!#U=-!%/0'm!#V@09!#mc-YQ3m!%/#,!%SI3Vp+01WQ2\!tg&V!%SD7V!%/cE!$0&~!$0&~!$0&+!#Kh,!s%1!$0#46yO3S7^!$/f76{Q7^!$/[^6Q5fO4S7_f4!$/O,2!$/g0!$/[-g!$~j-S7`f3Q5e!$/[]!$-bJ78Q5oQ!$->d74Q!$~bF!$,%Qw!#RPF5qQ5zO3S7a!$,7J!$zbA!so%!$,70!$,2~!$,2'uQ6C!$jh$!$'r'!s}`!$+f$!$ld+!u;C!$+6Z63!#L;Ga!#WwQ!#Xd1!$/1$b!$'h'c!$'dy!$mF%!s+$!$'j0!#3oF!$'O'7!$'O+8O2S7df5!%=i,7eQ16Q6Jf9!#CL&f;Q!#Y5$4!$'c$f!$'O%S7gQ16f<Q17Q7ff7!#:<&7Q2c!t$%hQ17Q6h!$jz,:!$'E%i!$'Y$!t^$:!$'B%jQ16fBQ19!tp$f9!$'h$k!t9%lQ19f8Q7DO2S7m!$'=~!$k%>!#jS%{f_O1p+02!uO&60!s:&!s5&r!s5+S7n!$&l&!%B6'!$&l/|f_O1!sU&!$'8'!t%$f?fSfUfxp+01lp+020p+024fWO!#QA$!#R}L!#QG$!#Qq$J!#<z$20Q2u!#Ri&!$&F~B!#Ro1!#RiLTO3!#>V~!#>V~!#>Vf!s%/!#>b2V!$G40RO2!$h0,`!$gq/!$Ge7!%Bh$TO1S7o!zd%p!sG07oO2S7q!s[1PO2S7r!s:'!%@6'V!%@v2!%@J'QO2S7sO3S7t!sH4\O3Q5_!%@_+!#@aP5hf4!s7'fQ15f;O2f<!#@5+!#@`$!s]/!sL$:O2S7u!%@J/<!sG0<!sm3!#AE65!se-3!se09O2S7v!sh3!#A^~1!$C>'fO2S7w!$IM;1<Q1f!#I_%73!%>?d!$@DC!tD$67O2S7xQ6cQ5n!#<R5!v/P!%AJJ!#Dg$!u|/5n!u|,7!#}|%yO3Q7x!%A@~1!$LM&!$F],zQ6@!#Ebr6G!#EbG!%@<&1eO2S7{O3S7|!#Em/S7}!#Ep<!%<p<AO6S7~!%4~dqQ4tQ61!#E4f!uh&!zA%?Q!xZ$!%;D%r!{h$!#EROz!#Ggf!tZ%6O2S80!#Gr+w!wA'81!t3f78Q!%6t&80!t$+2!#Hw`3!$Mh083!|6xz!#n?T|!ta+4!$N:-x!tLU!sw%!%99,!zfE!$xU+85!%8c:!#Imli2y4__x!s^%yi2z5__x1!#jy$zi2{!s5$!#lh${i2|!s5$!#ac$|!#JP_!s%/!#J\'9!#J\+<!$w6$!$O&,f=Q19f;!%s$&!%8D'!s['2p!s[$=!$O_06Lf@!#K3'!$N{&7f8!%8:57O2fC!#K,%f7Q60!#Jx&Q1YQ6>f?O2!~C$f7!#KP'=!#KC'?!%7P$@!s7-1^!s7'!tv$?Q18!$6[&f>f;O2!uF%1Yf!t&$!tH$2^Q19f<f=O2S8!sP&<O!$#/-!s+e!#KtTy!s+$z!s+${!s+$|!#L4AY!#K='|!#Ks%8!&Kx,O2S88Q!#L,$3sQ4HQ3nQ2q!#L6,_!#L?D2xQ2v!#L<&7fKfSfUfhfi!#LD6!#K$$!#LDZ!w[$!#LG%!%lQ-20O2!#LV~!#LVe!u2+1V!%n]1V!u2$f2!$mR~!$mR~!$mRP!#4#8!#dN5YO3S89Q5bO2S8:!sH&8:!%5N,8;O3S8<!#Ja=6|!$l;-f2Q!%5V/6}f7!%5Q&8=!#cp~!#cp'!#=Z%1Q5u!#El,S8>!#Eo|!%NZ+8?Q75O7S8@!#Erp!tS@!%W+$!#<f+5l!%T$_!so-wO7O7S8A!uCC8?!#BUf3!#dK4S8B!t$f6A!#b9$8C!#fu/S8D!t'au!#CZ1E!yyZ6_Q5yO7S8!%,&+!$irQ3Q!%962!#Apo!$iE<!#4$F!#A%'6Q1YQ7@f3!#dU,8G!#w&&cf4O2S8Hf8O2S8I!$%0+2Jf3!%P#&!#@N&3O2f;O2O2S8JQ6J!#?n%8!#@#$9O2S8K!s:+1^O2S8L!s=%M!tZ&!&;x$S8N!#@3%!%Sz$AO2S8O!%R#%9f8!%:aS!#?h`!$hu;f!%;9+!#dZ$9!s0$Q87O2S8PQ88Q17Q87Q6wO2S8Q!#dZ3!#?J8!#eV+!#dS{!%;m/20!u2+0!%;m1!#?:~!#?:^!#>p~!#>p~!#>pe!#>6,!#=RD!#<ND!#;ZD!#9_f!#9#D!#8DD!#7oD!#7P_n!#7P~!#7P_8GQ8IQ!#6P$8KQ8MQ8NQ!#5f0=O2S8R!#5i~!#5iP;!#5i&!#5\$!#5Q~!#5Q[;!#5Q3=!#5Q~!#5Qj6oQ6pg02=Mp!$gM3Sp,2SFf1f=f0f9O9Q2^Q!%<m%{!$cH/!s5%Q1|!s<&6t!#UR'7!$ym+2O3S8SQ1{!$cn&!sb'>!sb%!s<%!$z`'!sU$TO2!$z{53O3S8Up+01Z!w7'1Z!t7,!sE$V!wD%!yX%8VQ1{f?!t/$!%M&~!%M&~!%M&V!~V0;!#s'>d!%=-2!#sB&8!#s0/8!sb6!$5D&5!$5D$8W!#s;/2Q7`!$4p~!$4p&!#r,=dQ2G!#r,$S8X!#r00S8Y!#IFY7z!$5AG!#dNE!%8:K!#j|D!#j9D!#iYD!#i+[7=Q!&3P/!#;{P5yQ!%6l~!$2-7!|BD!$1}07d!%6D-S8ZQ16Q7A!#K:$[!%5|$4O2Q!%5j$7Cf:O2S8\Q7EQ!%5B$7G!#dm$6fBQ!%50~!%502!$0q5f!%4|0XO3S8]p+02?!#:a'?!#7E%d!#7E$d!$G9$!#<iKdO1!#79+!t-$^!s|$!%4r%}p+021p+025p+029f\O!#:h$!%4rlNO3!t-$!uH+5!t_,N!%4r&S8_!%4u~!%4u2!#=>$!#=8Lq!zi$Tf0O1!#;w+?!wX%!#:n$8U!#:s~!#:s~!#:se!#:vCe!#:v-S8`!$-j'5gf9!#:y/1!#:y=6Q7vO4!$I</9!sn'f!sn1!#;0D!#9i_w!$D;b|!#y40!#9i~!#9i~!#9i$!$I:B!%IF$!#{E'!#:;[4wQ63!#:;~!s+$y!#:AV!#:D-8!#ye+9O2!$E@-!$E=%!$Ay%7ff2O2Q!$Da$!&1<$B!#_R$!sD$if;O2S8aQ!$DT$A!$D<%k!#yT+!%Hl$fC!#:a~!#:a6y!#:g8!#:M%8^!#Jt%{fd!#O^$?!#:NK|!#;,$!s`,Q8]!#:H<!#PCR!#:H0!#9h~!#9ho!$mz,211000!s'$i2}1o!sQ$}!sQ$n!s+$oO;!s:$Xi2~2F!u,%~i302NVpB013!$&`$v!$oNG!$otO!$ooD!$k<-GO!$k<6!$l'/!$k<7!sH0!$k<7!sH0!$k<4!sE0!$k<PH!$k<:!uR2H!uR8!$k:/!uR8!sH0!uR8!sH0!uR5!sE0!uRQI!uR8Q!$k/$!uR-I!uR8!$lS/!uR8!sH0!uR8!sH0!uR5!sE0!uR3!tp/J!tp8!%D}-!tp9!sH0!tp8!sH0!tp5!sE0!tp0Q7Lf0!tp,L!tp8!%En-!tp9!sH0!tp8!sH0!tp5!sE0!tp120Q6oQ6o!sV$!%s]$Q33O3S8b!si&!#IE'0O3S8cp!$m\1!#IH'!sE$d!t#%!#4@$!$oH,OO2S8ef1!t8&!t'+!sv%Q!sv+QQ!si'!t_,1!t_$!t\'tp!$mN1!%s{$!t:-SO2S8f!$p_$6of3!se0!uC'4!%YV$U!so+U!u@,4!{s%g02>fp,!'Ly&f5f1O4Q!#_8-5O3Q6r!sP$@E!sP-6f2!sP%18!t@,6O3O2Q52Q2uO!&v:02oQ2u!&dQ$8gO2S8h!$mR%9Q2uQ1YQ8h!$n8>Yp+01Z!$n8+Y!sd$S8!&2k$!$n;,Y!#Ko3[!tG,j!t~&!tH$!&vh'8g!$880S8k!#LMq3h!tR,l!&w@+!uo+1T!sF,m!#UT-nQ3p!sA,o!&w-/8mO2S8pQ19Q8!$ql&S8q!sa'rQ3v!sa,s!&w$/8mO2!zX$m!&w$08tQ3z!s[,u!&vL+8g!&vz-8vQ3}!sN,w!sN-mQ2u!sN,x!&vn%!sQ+yeS8zQ8y!#OXz8qQ5EQ3t!&v=<V!'3C/8{Q4bfW!'37$8|!%{FG!$4o1!$Y9'7s!$r2&XQ!&CF/S8}!$5&&!s/J!&rL-O!&rR<6[!$Xe+!#dO+e!#Py0!s?,d!&qp]8?Q6`!#bibzQ4tQ6;!$-f'~!#NsC!$2-`!&dE-!#e~$38O2!&dM$90!#QUI!$TkQb!$2gF90!&d2'!&c+h!uD,75!$Tic!$4M$!$SWK!#RE9!$9Om!&8]%5O2S91!$PhS!sd&6O2S9!$yt'7S93!tq;5l!$;\ol!u$16nO7S94!$:s%O7O6!#W?z!ut%!&q''95!x:-!$u&o!%y\d6Q6g!%-W$7f3Q2JO2Q7AQ1!&`k&7!&`k0:Q!$P1&f8!&]H$96!&`k896!$7F&Q17Q8Lf6!#E//5!$td$9f6!#Em+f>!#EP-!sG-=O2O2!$PC'!#W:&!#Wd'7f9!s?$!$t{w!%y-Pd!#hc$E!#GI02!%?`'2!%?`&Q!#HQ,!sE1!$9e%QQ6RQ2f!&_|,!#Wx'!#DP'dO3!$u?/Ef[f^p+01Dp+01Gp+01Kp+02;fgf_!#kGS!$%B/!s+$l!tt&:!$uH,i!s+$!&_K%!s+$k!sR%!s+$!#XS~!#XS2!$%UR!&_I&8ieQ8ieO3!#Fc/!$PL/YO!'@',8g!'?r$97!s7$!sW$Zf0!#@h%1Q14Q15Q2x!sD$7f0Q2y!sB'fGQ51Q6WO6S98Q17Q51!sD$S99!s]'v!s]%Q2s!sy,fIQ97Q6VQ2uO1S9:O6S9;!sK%Q97O2S9<!#HI08jQ!#Gq754Q!'?s=8lQ8nQ8oQ8rQ8sQ8tQ8uQ8vQ8wQ8xQ!#Dl$!#HCF56Q58Q59Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ!'=F$!#E\y5;!#E\%P!'=$$9=Q8qf5Q3PQ8{Q4^Q8|Q3`f8!#Ei%^!#Ei/9>Q4bf_!#Ei$9?!'=-P!$Sc2U!$yX2!#F++t!#F++!'9@-!#F0$9@!sq&!s/K!#F0I!#p'$!$+23!#E{&!&B>1g!$U%/4Q!'92$!#FB[75!#;wA!$'Q&!$sZ%9A!$u?~!$u?5:!$u?6uO3Q9A!$u/d8?Q5lO7S9!$@#D!#Hf~!#Hf82`!#Hf'C!#Hfw!%=7H9C!#Hfr!uD+5y!yXG!$DBD!#H<P!#Fc<6!s@<94Q6=!#Era6@Q!#EE/!#F#F!x}%uQ6?!{S-!s$5!&@h~!&@h,B!'%lR6f7!#DW$!$p:1Q1Yf6!$UR$9D!$pE+3!'&8$!#v;-7A!#v;%f!'7=%9E!$1^%2JQ6M!#F}'?!#F}+;!#F}%F!#F}9F!$ot$O2Q8a!#Fv/8!#FU$8!#Fv,C!#Fv/8O2Q8R!'%Q&!#Fo1FQ19f9!#H#&9f:Q6N!$p=c!$H\g!#G6$!s+$d!#G<1n!#G<$O!#G<1!#fg'2O!#G<6!sE0!#G<18pQ8m!#GB,_!#GK<nO3Q8g!sm$f7fYfcfhp+01Np+01Qp+01U!#Ga$qfiO!#Ey$=!#DM,!#DY$!#GIM!s+$g!u/&C!#D^%6>O2S9GO2ei313H30pB2131i323H29!s3$2i333H!|a%33i343H!|t%3!&#<$g!s+$!'cU$!#HB~!#HB~12ei35!'+V%6pB213!%wQ$T!#Gm%[Q9GO2S9HeQ9He!s;,7!vX$63SB1!s\$6i373SB2!s3$7Q2vQ9:O6O3Q98Q99Q9;Q9<!#tI%28!%ZC8\!yt'1\!%ZC+l!sX$7Q16Q2gQ2h!sa9`!sa+`!sa,0Q2iQ2jfxQ!+@k%2m!#Hbf!#H>j!#IRF!#g@~Q5;Q9=Q3t!#H[99>Q4bQ!#HC<!#8O?!%Bu<7r!#g7%!#H'%I!#G_&!s/4!#I07!sb0J!sY'!s/J!#Hg4!#Hm=!s+%7_!$N#/!&c[$!#Hz'7`f8!%[8I!$_rD!#EcD!$tNt!%1a'9K!$:J$!#Ce\!sr-L!#ChJ!#H'~!#H'3s!#G{%M!#G{w!%YDB!#G{%M!#G{r!uD+!#E~$!voD!$ea~!$ea'!#i}~!#i}$9!${]1!#G{@uQ6cQ!#ig/N!#J&;@!#igu!tuO!&}y'O7S9OQ6G!#KEa7~!tDG!#j9'!$BR\!wu@M!u~2!%GV8BO6S9P!$C?6!#L`q^!#LfLi384__p8pB0138i394__p!t>$39!#;_V8ZQ8[!#J}+2Jf2O2S9Q!$CU$!#Kt%!s:%R!%<%$Q9E!$D&%!#lp$5!#lp0A!#Lq+6!#Lq%S!#Lq9SO2fB!s:%7Q1Yf<!$Dw$!%>D+<!%>3$!s7$0Q15f<!%>3$!#ME-!%>7'!#ME+G!#ME/!sG,!#m=$H!#ML5JQ86!ti+!tX%4!tG%fL!$E|`!#Mif!'OmMpB1138!s+$9!$FZ'XQ6P!vr%!#N0'w!#N0$X!#N01X!#Mi'X!#N06!sE0!#N0-!xa&!'PD,j!#`6$T!%z207Q9TQ5|O!$G~I!#Nb'!t}'!t1+fAfcfdfqp+0!$65$Zp!'0>%2Jp+02Np+02RfzfrO!#L,$!#Nrg!$[j'Op+02!&%O'2L!w#$!$qe'3!#KK$!#KD$3p!#Nb~!#Nb~!#Nb;p!#NW/!v3'!xo0!~V$Up+01d!#L{'dQ1YQ9UQ25!}8%O1e!#MV8!sY/!#MV&ei3:3FK!tb$3:i3;2_HpB013;i3<4INF!$JF$<!$IrATi3=3cf!sS%=!$Iy>213!#Q8$7!#PC/!{u-1[!tv+[!{u&S9Vf>Q3!%3w&!$AY$!#PX-!#4S$S9W!$A\2!sK0!sr&X!$A_2!sK0=!sK%Y!}w/!sH1!}w$S9ZO2S9[O2S9\Q2\Q9XQ9[f0O3O3O1i3>2H!vg%>Q1LQ9V!{&'!us>;!us4!tZ&]!us%9WQ9\!s/$XQ9[!tB$YQ9Z!tB&3O1!t>-]!t>?6oQ6pQ6qQ!'6R2!#S2~!#S2~!#S2~!#S2R!#>ZD!s%%!#R]1!%n>'7q!#R]0^!#R9&!s/~!s/[!#Sq:!s$5!&0lC5f!%mm/:!#T=/!#ut':!$gCC7vf6Q7u!%nX$!su-!'9]_!${6J80!#t~+8XQ6!#tse74!'4oG!#rc:!#LSO9K!'1=$!sE;L!#Q5&!%l1F!vG@7{Q!$@g-!#TSq!%l}G!#{B%AO2S9_Q5k!'|O%}!#T^g_!uO'!%m-e!+%Z%k!vJJ!&4]a!#YC-9_!#YC%`!wnx9P!#YCG`!#YCr`!#QVACO6!w{d!'>/$!%nC+9a!w~D!'=OC!&7jD!#{qQ!#Xm;!v7:DO6!sr<O!s[;E!vl%!#X&]!t#:F!&k@C!$sn${!#XBcw!tQ;G!uR$!#Wm;O!$t:x!,N$$!#}eHB013!#W{$9i3?5__p!%pD$3?i3@!s5$!#Dd$@i3A!s5$2!s5$A!#@oe!&;t6:O2!'@B27A!#Xb&!#Hd$9Q!#W?$6Q9R!+$c$f?!#Xl$!#XW$!%p+&;f<!%p+5;!%p+,Q6K!#XC&2c!+%?'JQ1Yf>!#YS0H!#N#&Yf?!#YS%b!#YS9bO2fIO!#YS+>!#YS$?!s7-1^!s7'!uu$>!#YS4!td$9f=!#YS,N!#YS/!sG,!#YS$OO!#YS4QQ19!%qJ&!s`%!s4%fS!#YQx!s+/!%qS`!#YiS!s+$?!s+$@!s+$A!#Y{'R!#Wt+fO3S9cO!#Z00q!#X1$RO!#Z00!$gR'2R!#Z06!sE0!#Z0?p+01L!#Y|$!#Z0,6S!tS0!th$dQ!tk'9c!#Z]3c!#Z]-!s|+!+'b4!#ZpB!ue'Q9d!#Zj%kp+01Fp!$Jw&Qp+01Tp+01Xp+02Dp+02Hp+02LftflO!&k4$!#Ztp!u|'Z!tj%!&c0'2F!u-,Z!'ET/!#[0~!#[0~!#[0`8!w]$^!v='1^Q8S!v3%S9eeQ9e!wW%mi3B4Hiv'pB013Bi3C3!s3'!tc$!#UI&!$~9'3D3HI!#Yq$Di3E3HI!v}%EpB012!'Gf%!$}sGo!#Zx<i3F2NA!tT$Fi3G2Hi!s2$G!sX+1!s~9!$~M$!#9B'!$z+6J!$z+8!s[AK!s[6!$vx$!sX;M!sX0Q!,9>7!&`P$f1!+7L$9fO!,9>@!sn$9f2!,9>5!sO$!#`42!t-,!&ch'!tm+NQ2t!,J2$O2Q8ef0!tm63!se%3!,7+&!tj?4!sR%4!tjL!sW+!tj5QQ2tf4!tj&!sc8!%C5$f5!sc6RQ2t!,J~$Q!$wG$!sc4!+iv$f7!sc6UQ2tf8!sc$!$U?$2t!&el$5Q1F!,IX&1O!&{d$!+C<$!&hd'8!sS&!t+$!s_+EO2!$^0-!vz+!%l'$f:!vzG!#p&+!vz2!t`&Q2t!'>[$f!,=J2!&0?,!t5$g02Acf<!'<[~!'<[~!'<[Lf`!uh$f`!v%,T!'<GS!%`U1!vu-V!&/$~!&/$4!'<F~!'<F~!'<Fy!'0F2!'0<-!#Oqf3!'<3Gg01clS9gQ!$p/'1>O2S9hQ1HQ1gO1!+7:+9i!#P<,9i!#O,G!';L'6f1Q3@O2Q9f!#GW3!':k%!zV+`O2f`fTO!+F2$!&]#\fV!|M$!{J~!{JeO!'0a$q!#>1'!#6=:<!#5Z$<!#6=4!s\?!#MJ+!s\0!#6q,!':G%!sf:!%Xr$f?!sf+Q16Q!&}:%!&}7&!%[0$9f@!&}1'!t'+A!t'&!&|L%!&|I&f!'^~$fCQ!&|0$fvf5!,_'1f5O1Q7]O3g02CXp+01efE!&`G~!&`G~!&`Gc!&9j?!s+&!$d'%4Q5g!+#J$!#lW'7Q6}!&\a4e!&:H5!#l{~!#l{,!&v}M!'|{D!$Cas!+cD+!&91a!so-w!#dkF!#htD!#d`~!#d`+!uh:85!#q+1!#hv?!+{}$!$FX+j!#a;y!&Q<W!%~X;7Q18f8!$\sW!$\ga!#Cw$i!%c~%ZO1Q1|fZ!$4H$kO!#X_$k!#Xq3k!$4PM!s}%fi!%UC$p+01Ep+028p+02<p+02@fU!$|GS!'P=48f_!'ZN~!'ZN~!'ZN~!'ZN~!'ZN'!#hUD!$$6$!&LM'!'1x-89!&p=P8W!$U717`!#9\4h!%gq/!%|Q/!$#^~!$#^171!&n]g!#5H@t!$Hw/S9l!'2@x!&jn>!'1`C|!tr0!#:3F9l!#:3d!tbAbQ!'1wN!%j`[63Q!&fR/!tcAV!vG1!#to~!'0H[!'/y$e!'/y&!'/^0!#ga$2Q8HQ8\Q17Q9Df:O2Q7jQ7lQ17!&J'%!']A'9!#;;~!s+$!'-}DZO1f!+2u%!'-z$Z!#;/&2J!s5,!#;3;W!#;y%!#</'!#;D&!#;:A!%iZR!'dQ5f_!'fB-!#=;+!#;N~!#;Nc!#\9%~!z2$!#ii$!%h^m!%jq8!sF$5p+01V!,Qn$UO!+~Z$Xi3H2NWpB013H!'\CC3I3H!,x{$3I!sS'1!u%?4!#k:6!u%511!u%:!uI'!sFv!%_7,B!yH$013!v2$36!uQ?!#o,$J4FKB!#o-$Ji3K4VSZ!$$Z$Ki3L4INF!s4%L!vpEM3cf!sS%M!$K2@2Xi3N2A!{;$3Ni3O2A!{%$3Oi3P4VL!#Dr$3Pi3Q3VAB!sy$Qi3R3VIM!s3$R!t[ES2R!$Lf$S!#p:Bi3T3UZ!$'7$T!sSEU3UZ!$'U$U!v{+!sS<V5VLOC!v3%V!t&EW3FK!#rL$W!sSEX3FKR!sS$X!sSEY3TOP!sS$Y!sSEZ3IN!w<%Z!sSE[4FR3!v/%[!sTE\4AB4!zZ%\!sTE]3A!xm&]!sSE^3ALS!sS$^!sSE_3ALO!sS$_!sSE`3A!uX&`!sS?212Xg02EKQ1HQ1CO1S9!-[@'2g02F5f2!#J3-f1!,WX%`Q!#fLn9j!#f4EQ!#f/$9hQ9m!#FU+7S9n!#@m'9n!#@5BQ1!#rn$!#rW%!#wn,!'ed%1!v6$!'oh$f6f5O!,,h$=i3a6__sat!$#r$ai3b!s6%!#|1$b!s<%O2O6O2Q1Qp,2WM!-^N%f0O2i3c1X!wV$cO4i3d2HC!s4$d!te$!#t>%g02G<p,!-a<-Q!-a7&p,1mp,2m'O6ei3e3WA!#5W$!$#%$ei3f3LO!sz%fo").
Qed.

    (** Orig/ r3: [presFA F (winArmA F)], over the locals and V, the contract's window (ArmStmtA.arm_postA): for
        EITHER footprint *)
    Lemma presF_armLA_core : presFA AI F (winArmA F) m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#0V<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g008bS11g000NS12g000jS13f0O2g001HS14f0g00@aS15g00;FS16g00;dS17g00<IS18O1O1S19Q16Q17!s%4!sE&:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2S1Ag01f_p,2rcp,2AIp,1Fg02HLS1Bp,1FO1f1O5g01i@g009=S1Cg01i[g01j=g01dOS1DQ1;!tA%EO1S1Fp,2m'g01j`S1Gf2O1O1p,1mQ!s3'O3g017oS1HQ1CQ1Fg01k^S1Ig01l[S1J!sS/3g01NBS1KQ!t'%LO3O1S1MQ!sc'Q1IQ1J!tA$Q1Gf3O1O3Q!sM%pB1000p,2MU!su&g00kRS1NQ10f2Q10g01`hS1Op,1Wf0O2i201zpB0120p,3AOKg007N!v<&1FO2Q11!tE$0g009WS1Pg00:7S1Q!vJ%!wW$!w/$RO2S1SQ13O3S1T!s]$!xN$dS1Ug002AS1V!s~$!s[&!x45>!vI$1S1WO1S1X!s2%YO1S1Z!yA$<nS1[!tE%O2S1\!t2%Q1UQ!s='g00>=O2Q!tl'O2S1]!sM'Q!sJ+?RS1^!sH,_!sH'!s:&Q15Q!z%$g00A>S1`Q!s%,!z',aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!vV+Q!vQ$3`S1h!t,'!vI$i!vI&jQ!|&$AcS1kg00B:S1lQ1lg00BZQ10O2!s'$S1mg00C`!u:+E0S1n!u:&3S1o!w7+F?!ua+!t8$g00F\g00GoS1p!sW&!um$q!tG%I=S1r!w_$g00JNQ!sK,S1s!v{$sg00KbO2O3S1t!s[%M;S1uQ1kQ1u!}r$NPS1v!t\,wQ!sy,O_S1xf1O1!sr$!s0$g00Q3S1yf!tX&zO3!zx%i211bpB1121S1{!t9%RGS1|!vf$0!uZ$kQ1ug00RaS1}g00T6S1~f0O1Q!v~'g00UKS20f0!|$%!tf+!yC%g00VfS21g00X7S22O2S23Q!sU&!s4$4i221c!{{$2S25O2S26!tI%g00YIS27Q10!t6$YiS28!|&%ZIS29Q!s4$!u_$!{H2!yT+!s//7Q!yr0;O1S2:!{k%!s$=!t%1!sl+!zT%2!sj$<O1S2=O1S2!|a%2g00[`S2?!u-$O3O3g00\@!xY/2@O3S2A!w$&!uX&!uE&29Q!sa+Q!sO%B!wb%]Qg006AS2C!z/&!vm%D!|_'!~E8!s%8!v+2!s;$!uC%EO1S2F!ut'S2GO!v=@S2HQ!t]'O2S2I!#3++!tt2J!~O+!v?$^bQ!|-02KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YQ!#6k%4O2f0Q1TQ2Y!ta$\Q2X!sB'8!sB%!s9%1Q1]Q2W!sB'<!sB%!s9%1Q1_Q2V!sB'@!sB%!s9%1Q1gQ2U!sB'D!sB%!s9%1Q1jQ2T!sB'H!sB%!s9%1Q1oQ2S!sB'L!sB%!s9%1Q1qQ2R!sB'P!sB%!s9%1Q1tQ2Q!sB'T!sB%!s9%1Q1{Q2P!sB'X!sB%!s9%1Q26Q2O!sB'\!sB$!s9&1Q2AQ2N!sB'`!sB%!s9%1Q2BQ2M!sB'd!sB%!s9%1Q2DQ2L!sB'h!sB%!s9%1Q2IQ2K!sB'l!sB%IQ2Kg00dAS2ZQ26!#8p-!#3P'O2S2[fA!|=$3FS2\!tu$[!yE$d[!#:k'!{OP!s%A`!s%:!sA>!s%5!~i&]O1S2^!|4;_!s1,`!sJ9!s$GS2aQ!#=m'O2S2bg00ec!v9/!#>3A!s%V!uq=2_O1S2c!u-E!s$AS2dO2S2efD!y0$|Q10Q25!yW't!{3%0Q24Q!#:/&Q1}Q1~!#;+$!#=}&20f1!#9x1S2fQ12Q!#9f$1!vP%g!s~'x!s~%!su-3!su23!su4h!su,4!su%ifQ!sd&5!sd25!sY%jf1O2!#=6&Q1xQ2jO1S2kQ1UQ2kQ1y!s7$O2O3S2lg00fk!#6@+1Ug00hVS2mg00ibS2n!xN2;O1S2oO2S2pO!{}%WO1S2qO2S2rg00aBS2s!#C8-Q1ZO2S2tO1S2uO2S2v!uH$s!#CI+1S2wg00j?S2xO2S2y!#Ej$2vQ2y!vY'~!~2%!s9$2!#DF$!#Cz/p+01BO2Q14!s0$Q1fO2O2Q1H!uQ-!#>|+4oS2zO2S2{!s^32JO2O2O1O2!t5$|Q1m!s%$!xt%mf0Q!#Br,2|!t+%g01mcS2}f0!tW%C!sw+C!w:$!s?$g01o5S2~!#?l$S30!t7$2pB012!t=-u!s%$1Q1w!u[-x!t$:!s?%Q1y!s{'1!ul1!uV%!s[/!uV'S3!tL51g020GS33g021]!#MV+O2S34!vG+H!wF'!#5k7!}d/!s8+!sA/!s2$2FO1S35!}\CO1O1S36!xJ4!#3m:!tH2!s>1!t=K7!va$!uZK!#4L1>!t+C8!uC4UQ38!#Cx52]O1S39!sb/:O2S3;!tmJ!s/2!sA$!#B8C3<!tm7<!t4$XO1S3=O2S3>!y{%!{`%235S3?!s]7?!s]$:O1S3@O2S3A!{W%!|n+!#Ij-!uF,!~-&f0!st$f0!~$$S3B!sW&!|,2!|&'!#5H$4f1Q!{i%!{@,O2S3C!sR$!{{,!t',!{u,D!#O2$!|4&s!#Jy$O2O2i232a'!su$3!u6'!#4D%!|k&p+01@!}d-!#4A,!}f0!#4A$3!v['!sS4D!sS+D!#4n3!~$%!sH/!u1,E!t]-EO2S3Ff0!t,6F!sc+F!t,:G!sH+G!t,-Gg01bRS3Hp,3locp,1F!t<$,1Sp+01Hp,2WAg01WKS3I!sf&HQ2tO2!tP3HO2g0137S3J!#9I'1Q2bQ2eO2S3Kg0155S3LQ19Q1!s9$MQ14Q13Q19O2S3N!sw$3!sB$!s?'fO2!#Ph$S3O!s/'P!sN'!s\$Qg015]S3Rg0169S3S!t,%f1O3pB0000i242Ha!xP$4S3TQ3QQ3R!si'!z<$U!#Ym%B1!sI$Vg016]S3W!#T60S3X!s\'!#WD+3Y!s:'!sH$Z!s4'SO2S3[!s~+!u-$\g014DS3]!#<b,2oO2S3^!s]'!#Bh+!s8&!sF%_!s4'p!v,'!sz'`Q!vn&?O2S3aQ!vc,?!vc,@!vc,b!s/'c!u~&!vN&?!vN,!vH'd!vH1!~C$e!vH1fQ3WQ!#Xe03g!sW'!#HR+3hQ!v8,iO2S3i!u<1jg017NS3k!v84l!#^t&0Q2o!#Yg$3mO1S3n!#Z;&!#@M+Ug00mGS3oQ2o!vI$S3pQ1P!sz4qO2!#WV&S3rg018HS3s!sM4t!v]&!s4%u!}%'3Q3qO2S3vQ14Q3q!sE$O2S3w!sx'xg018oS3y!sx4zQ14!u=&2S3{!sx$!s7$3q!x_%3q!sB$!wu,|g019VS3}!sr4~Q3m!v7'p!v7$!sZ&40g01:<S41!sZ342!sZ,3q!z'-!sa+3g01:bS44g01;>S45!si46eS47Q46Q3k!xg248!wq,1R!wq%49O1S4:!s<'!sV+UQ3oQ1RQ2n!sk3;O2!y9$!tb,<Q3s!sL3=!{@'!s4$>Q11Q3i!s:$i!s:$O2S4?!sg'@Q3y!sg3A!sS$!tt$2S4B!wP&1R!tJ$!xU$i!wP14CQ3}!sl3DQ49!uR&4;!wJ0EQ41!sT3F!sT,1i!|,,!sZ+GQ44Q45!s]3HeS4IQ4H!w8$!#4>/4JQ!vz,Q!vz7!sU1KO2Q1S!vz/L!vz$!sL1MQ!vo&[!v1$S!vo+N!s\'O!vo$!s\1PQ!vd0S!vd&S!vd2Q!vd$!sa1R!vd-K!vd0S!vd$!sT1T!vd-S!#70+!sZ+U!vd'!s]1VeS4WQ4Vf4g01<IS4Xg01<cS4Yg01=IS4Z!yf'O2Q4>eS4[O1S4\Q4Nf;Q!s3%]Q4?fBQ4XQ4YQ!sW%!~[%Q3ueS4^O1S4_Q3wf3Q3RQ3QfHf0f1O2i251!#9v$5S4`Q3QQ3epB1!s5$afI!sw019!sw%NeS4bO1S4cQ3bf6!sw&O!sw%!sr'!#7H$U!sr'efPQ!s[%fQ3Op-!#B\$0Q2?g01=jS4gO1Q27Q4gO1g01E8S4h!#mh$EVS4iQ10f!xW$jf1g01F4S4k!#ak$4g01FRS4l!#de%1G0S4mg01GTS4n!s;'H?S4og01H^S4pQ4pg01I>S4qg01I^S4rQ!sQ&Q4oQ!sG$Q!sB$JBS4s!sB;fS4t!tq%L[S4u!uG$8O2S4vg01L4S4wQ!s<&!#lF%2S4x!t~$M>S4yO7S4zg01M^S4{!t27f4O6O7Q1KQ4pO1Q4zO8g01QX!sR,qO2S4|g01R:f0f2Q!yO$RlS4}g01SLS4~O2Q1CQ!s6%lf!vb$Q4~O3dg01TX!tk$3f1O3O4S50i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x`$9i2:4__x!xn%:i2;4__p!sB%;S51!x`,11Q12!yB%!t]$12f1f2!#>z,129!s+$:!s+$;S52f0!#Cb%l!#AK$53!s3&!#I$&UO4i2<7__arith!tm$<i2=7__sat54!s7$=i2>!s7&3!s7$>i2?2z!sT%?i2@!sC&0!s7$@i2A!s7%49!s7$A!sN'B2H!sf%Bi2C2H!sD%Ci2D3H15!s3$DQ1!#ES0bO2ei2E3H1!sT%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$H!st%i2I3H1!u;%Ii2J3H1!tO%Ji2K3H12!s3$Ki2L3H11!s3$Li2M3H1!uA%M!tp'N2H!tA%Ni2O2H!t@%Oi2P2H!t?%Pi2Q2H!u;%Qi2R2H!tD%R!s+$Bi2S2H!sz%Si2T!v=&!sy%T!s+$!vC%@i2U!vk&!t]%Ui2V!s7&!t{%V!s+$>!s+$=i2W1!ua%WO3Q!#I>-u!#7P$2w!#I8%Q1N!yX$U!#97/2oO2S54Q2mO2S55!sH$2f0p+01I!#4>%0g00l0S56!#7;+!#Lt&!#Bp$54O2S57!#Gd,Q14!#:W/57!#6O%O2Q!#Jb+3KQ3MQ3PQ3TQ3VQ3XQ3\Q3]!tk38Q3YQ!#GP'54!#GP159Q3^Q3`Q3aQ3cQ3dQ3fQ3gQ3j!#<G/!sr%:Q!#E6+!tn11P!sR3;!#<?,5<!#<?/!sG%=Q!#Dk-5;!un%5;!sE&>O2S5!#@;&5@!#<J/!sH%AQ!#DZ-!sg%2Q5;!#<J05B!#<J/!sa%C!#Cx+54!#<J-5D!#<J/!sT%E!sT-;!#<J45F!#<J2!s]%GeS5HQ5GQ3lQ3rQ3tQ3xQ3zQ3|Q3~Q40Q42Q43Q!#Df$48Q4<Q4=Q4@Q4AQ4CQ4DQ4EQ4FQ4GQ!#@x$4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4WQ4VQ4\Q4NQ4]Q4?Q!#<d$IQ4^O1S5IQ5?f4Q3RQ4dQ4aQ4fQ3bf7!#<1%W!#<1/5JQ4efX!#;}$5K!#;}$!s%5!#6U&!s%428Q4gg01>VS5Lg01?BS5M!#:O$?kS5N!s1%@TS5OQ!s%@g01A3S5PO1O1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO2S5[Q!tF'ARS5\!s1%B;!s-&\!#;c&5]Q!tc$Q5YO2S5^O3S5_!sa+C:S5`!s1&cS5a!u[$6Q2]!sb%b!sb'UO2S5cO3S5d!sb%Q!s]$Q!sH,RO2S5eO3S5f!sH:QO2S5gO3!sE1!tA$!yl%h!sP'OQ!v5$2S5iO3S5j!sR'!sG+PO2S5kO3S5lO3S5mO3!s$'g01DLS5nO2S5o!ws%Q!s/0?Q4g!#|?$O3!#AQ&Q4hQ10!s+'iQ10f4O2S5pf2!s5&5O2S5qO4f!sR2!sX-8O2S5rf8Q!#Az'f8!sA&7O2S5sO4f3!s7&6O2S5tO4O4S5uQ!#BD%Q4m!#@?6Q!#A~8Q!#Ay8Q!#At&KQS5vQ10!#L_$5wQ!#Ao'2:O2S5xO4Q4yO7Q!#A]9:O6S5yO7S5z!#Ac+!to:m!#CS9NdS5{!u3TQ!u-%!y&%|g01OHS5}Q5w!u$&O6S5~!tb,!sp?!#DX%!#v_%2S60Q5}g01PRS61!vF%Q5S62!tD$|Q4vO3S63Q5xO3S64!t>'8!uwDr!u[\aO2S65!wc-;O2S66!tI&S6!wf<;O6S68O7S69!tmBg01VgS6:!u1P!tC9<O6S6;!uOA!vw$!w@':O2S6<!uR'<O2S6=O3S6>Q4w!uy&!#yZI!#{9>S6?O2S6@!ww'7S6A!w[^!#{<S`!s%R7Q1YO1S6B!uI=!s$IS6CO2S6DQ4wQ6<!yK+E!x-;=O6S6FO7!#Lo-m!vEU!xQ%!vK;!$$O$S6!#nZ'S6HO2S6I!sX7!#r:-aO1S6JO1S6K!u[1LO2S6MO3S6N!u`$=!u`+O!u>C6!u`a!}\&!u6$P!tJ$!uq$6<Q6IO3S6Q!tX+R!tXD!}7g>O6S6S!wdG6QQ6MO3!|vT!s%+!$&rDS6TO2S6U!uz+VO7!},X!{#&!vk,W!uv;?O6S6X!{#j!#4D%]O2S6Y!vD9!}Y/S6ZO2S6[!vs%60!t|+\!tZf66!tO'!t3$]!t3&Y!t3+^!#9{v60Q4wQ4!#>J&S6_!w?;@O6S6`!w=/!v~FvQ6UO3S6a!t40O8!s$7Q4|Q!#U|%!#S=$!#SO$8!#XV$!#XN&X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x7!s4$\i2]4__x!t$%]!#YB$i2^4__p!#JC$^i2_4__p!t6%_i2`4__p!t6%`i2a4__p!t6%ai2b4__p!t6%bi2c4__p!t6%c!#JvP!#P=&f7O2f8O2S6bQ3mg01U7S6c!#NN%6d!#Nk$f4!#ft%2of2O2f9O2S6e!#Nu&!#xQ&af6O2S6ff;O2S6g!#}&$f=!t6$Uf6!s\%hQ6?O2O2S6i!s^&6C!s^%jf!#~V%2Q1UQ6HQ!#7-$kf:O2S6l!t1&!sk$m!s3$HQ1Uf9Q6H!sv%n!t?&C!sh&1Uf:!sC$S6o!sr$Q!#3F$pO2!tH+Q6oO2S6qfD!tI,f=Q6ZO2!tE%r!s:+1ZO2f>O2S6s!#^<%<!u_%tfH!sa+;!t2&uf<!#Ut0!s+\!#_-0X!s+$Y!s+$Z!s+$[!s+$\!s+$]!#_R$!s+$^!s+$_!s+$`!s+$a!s+$!$Lj$c!#_s&25!#_s$6v!vT+!#m5+!v[%w!wO&x!sP&y!#Vf%6wO2S6z!s^'!$8U,n!#Yq$!#ya02H!#wW-6{Q2eQ5>Q5;!sX&!$7V,!#vo+!#ng'!#_n+25Q54f7fRf[fhfifsfvfzp+01gp+01kf^OJ!~$$<i2d!#]E%!#^J$d!#]?$!s+$?!#]y$!#^,,!s8%!#^b$!#_R$Hi2e3H2!#^&$e!u]&54!xP&|p+01jO2ei2f3H!#3J%fi2g3H2!t>%gi2h3H2!#_c$hi2i3H2!#a%$i!sy%i2j3H2!#_C$ji2k3H2!#4?$k!s+$E!s+$F!s+$G!t`%!s+$D!s+$I!s+$!ua%K!s+$L!s+$!#a^%!s+$N!s+$O!s+$P!s+$Q!s+$!#a@%!s+$!#a%/!s+$U!s+$!#`k/!s+$!v^%S!|G$|!#_~%S6}eQ6}!v<$55!s;&e!sO$WQ2wg011^S6~!#`?,S70O6O3f0!#_fC!#_2:!#[I~!#[IC3Q3RQ4`Q4aQ!#pG,4dQ4eQ!#o{&!#6x5!#Uf%L!#W2&!#VU$SO2S71!s:'e!s/'g!s/'iQ5kO3S72!#V=%5nO2!#VP+S7!#VO9!#U{,3O2S74f4!#U{,2!s2-!s_15p!sO0!s2-O4S75!#V6uQ!#QA-1;O2S7!#QA'7!#QA;6O6O7S7!#S,C7!#C;l1`!$9?$79O2S7:Q6[O3S7;!#@\07<!t>f76Q6]O3S7=Q4wQ7:!t'+>!#Bov4x!u9$v!t4+?!w;;7O6S7@O7S7A!tW+!#Yc:!#K%O8O6S7B!tuBvg01UTS7C!#Or/38O2!s1':O2O3!u=+DO7O6!#CsP!#Ck$!#Cc$!#C'$!#B{$!#Bs$!#B/9!#A/&2O2S7Ef4O2S7F!s:&!}2$G!#>W%5Q6ZO2S7H!s=%I!s=+1ZO2f6O2S7J!#?=%5f4!#BA%7KQ11f;Q14f5Q!$BW%!#Bz&!#>w]!#>_/f0Q12Q!$DE$lO2Q53Q2e!#<z7!#<q+1lfSfjp+01^p+01bfUO<!vo$<!#8},!#91$!#<W:!#9s$!#:E$D!$>E+!tV%bO!$>E&b!um&O1!#9K$!#;Z~!#;Z+S!s+$!#;`LW!#:j~!#:j~!#:jW!#9m,!#8cD!#7Lf!#6VD!#5sD!#4d[!#4IDQ!#4D2<O2S7L!s4'=O2O3S7M!#4J'N!#4J~!#4J+7FQ7GQ7IQ7JQ!#3O0>!#3O~<!#3O~!#3OM<!#3O3>!#3O~!#3Oj1l!x,%O2S7OQ1kQ7Of0p,1SO3S7Pg01X_f1f!sE$QQ!$Qn,g01ZBS7Rg01WeS7S!sl%f1O3S7TO2!sH%XBS7U!s@/Vg01[VS7WO!$SW'Q2xQ!sX&Q7V!#O'-!#S$&7TQ7VO2O2S7X!#5O~!#5O~!#5OJ!#Y>A!#IM2c!s/&!#IK-7!~]$YO3O3S7Z!#I:%!#J,7TO2S7[Q7Z!#Ia3!#y197!#I8+5qf7!#H~+S7\O4f7!#J56!sI%f4Q5s!sI%!sZ,]f2!st't!s@1^O4O4!#IvC!s=9!#w8\1RO2S7_Q!#w317`!#aKI<Q5}!#cu&2!vN$_!#IE+2E!{:$3S7aQ7:O3S7b!#af'!#d%w!#LX,6JO2S7c!#8`'d!#GB:9O6S7e!#hKE!t_9!#lqP5y!#f;F!#uL,!tE<8!soG!uv+!sq$6;!u\E7d!#O6lbO2S7fQ!#j|'!#t{&!#O$fc!#O$%g!u]$f!t$g7:!{l0S7h!zbx<!#R/1iQ6F!u0-!#ApP!#s>B4xQ7C!#o>,7j!#AO0!#AU]Z!s+$[!s+$\!#Ag5B012`!s+$!$Ld$b!#8?J49!#An'S7k!#j;%3!$R1'f7O2S7lf4!$<`+!#P2+5O2S7mf8!#<X$!#hz$:Q12f3!#j1%!#C&%2f3f6!#<]$f<!#dj%a!t$%n!#PE%9!#P\%of6!#hI'9!#r%$7pf:O2S7q!tk&9!$X6$7r!#Pl%9!sp%sfB!t?%DQ14f8!#P}$t!#DEN!#DWN!#hy4!#hsA!#D{$!#@U'VO3S7up+01o!#CX'oQ1f!#?w%uQ!#@e'!sP$v!vT&xQ7!$Dk%7R!s1%2eQ4K!#Ek7!$TX+Q7v!t-$f?fSfTfmp+01ap+01ep+01ifXO!#Dk$!#Ezc!uU+LO3!t-$!uR+e!uG,L!$ls$!#F6~!#F6ei2l2SW!s2$li2m3Hiv!|g$mi2n2!s2&n!$I/0h!$C$-7w!$I/$7x!sH$!${{+f0g01\fS7yO2S7zp!#h0$!vE&I!sG'^=S7{O2S7|!vJ%!t>$0Q56!#n1+1S7}!#J:&oQ2oQ7wO2S7~!#nS,Q14!$a8/7~!$Ic'S8!#h~\]!ub281Q3h!$I~+7w!$I~182!$cA/!sZ%3!$If,!tq11P!sR3!#4+,S85!$b{/!sG%6!$If/84O2S87Q14Q84!sH&8O2S89!sj':!$b~/!sH%;!$Ii/84!|v%84!$Ii08<!$bs/!sa%=!$I;+7w!$Ii-8>!$bs/!sT%?!sT,8!wf,!sZ,@!$bs2!s]%AeS8BQ8A!#K1~!#K1DQ5IQ89!$Ib$3QfP!$IQ/8CQ4afQ!$IQ$8D!$Iz'5JQ4eQ!$IbZ!#Ju,!$HA%Q!$Gg&!$En,c!$FV+!#KC$WO2S8E!s:1VO2S8F!sb4eO3S8G!s=4gO3S8HQ!$F\+S8I!#nw,S8J!to&!s/+!#Lo2OQ5ZO1S8KO2S8!sB+\!s+$]Q5[!u&,dQ!t&0!$GM9!$F&D!$D[ZQ!$CXJ!#KK%!$BzL!$AUC!#IL:!$?%<6E!trB>Q4wQ!$CK'!$4\F!$:gf!$9yr6FQ!$7x>6WQ6S!uRH!$5vC!$53[6_Q6X!#Gw\`!#GwG!#RO$a!$8o+6GO1S8M!#p/-8N!#H:6!#H@o!$4X%!s+$!#HF<B!$4$T6bQ!$3^'5Q!$3M,!$39$!$2v$6jQ12Q6hf7!#]O%6lQ6mQ!$2C'BQ!$1~&6qfC!sH%rQ!$1Q$6tfG!#GC$IQ14f<Q1UQ6uQ!v`$2!#GI`!#G[`!$1VQ!$1F&7w!$-2$8OQ3@O2S8Pp+025O2Q6vQ6yQ6zQ!$0]$88Q84!$0]T7w!$0]F!s+$!$0R4U!#E5,!$0R5!s+$e!#D@+!u2$1j!#D1'jQ1UQ8O!wc$S8Q!#GQ-!$o$$g!s+$!$lN$!$0F%!s+$j!s+$!$08~!$08e!%D',7xQ7yO2S8R!#G&4!sC${O2S8S!uw%S8TeQ8T!$0W's!#G--8UQ6~!s70VO6O=i2o2H!#@%$oi2p2H!#Gl$p!#h=$n20010!s#$12!s/&!sF$Wf0O1!%EA2!%E-&Q!%E%+!%8H-!%DiX!sh0!%DV$3E!sm41Q33Q!%Ct$CO!%Ct0!%Bg$!%:p-!%Ab2!#yu$!sH0!%@=1!#mn$!sH0!%?4,Q!%?/$!sE0!%>t>!%=o$!%=Q-D!%=Q/!uP$!%=K+!w+EE!tH+E!w+Z!sh0!%H\7!sH/!%K4+!wM=D!wM8!x<0!wM8!sH0!wM8!sH0!wM5!sE0!wMQE!wM<Q!%@'$!wMA!%@8-!wM4!sbB!%@R-!sb1!%A\,GO2S8Wf0!sm=!#3$-!sm'!sK$kQ1mf1!%Ol,!sa,1!sa%J!sa+JQ!%Od$1O1Q2~!%Ue$!so%!tX+KO2S8X!%Ul%mf3!t#84!t#%M!t#+M!t#&4!t#%4!t#'g025]S8Y!uN$!so&g026;S8ZQ1mp,2LAp,3LBLO3S8[f5Q2Z!tH&5!tH0!s9&8[O!%$h$5!s9,Z!t'/!sH$O3g026X!%e3'p,3RNGg0285p,1sO1p,1F!tJ-p,1mf6p,2HPf0O:!u^$!%WS%2}f6!#TI$!s0&2~f6O1O2S8\!v0+16Q18!sB-Q12Q8\!#vj4!s}07!s}+7!sa%7!s}%]!s}77!s}+]!s}1!x$-QO2S8^f0!t3/9!t3+9!so%9!#p4$!t05:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!$Ik-!ty+U!%\f$!sl0=!sl1>!s<%>!sl3g0299!sn'X!sg'!s3$g02:Gf?!s?0Q!z:1!yD%g02<7!xn$!y2$!z<&_f?!z<,?!z<5?Q8_O3f;!z<$!#{n~!#{n~!#{n@Q51Q!%0g+2<!wR&c!wR%!xo&!s@%!s=%f^O!$L>$!#dkL!%3=$!#B9$J!#3V%Y!#EQ$2!$JJ&!#C;|o!s+$!tR%!$7}~!$7}~!$7}u!#NL+!#Yp%!$$-2jf1Q7!#~sF!$CrO5O6!$6LL4xQ60O3S8`!#RT'a!$aGS!$e<+!$w8$8bO3S8cQ4wQ!s~+!#S9S;!#R=01f3!%[p%U!%:c$S8d!#68$2!s9$!tM,Q1Uf2f3O2S8eO2!#PR?;!#6/$!},%!}9$O2!}K&!s;/f^O!$Vl$!}G^1U!}C$!vD/f!~h&Y!~h%Y!~h%!}c~!}cf!{04!$-~$!{$,!$-0?w!y%$!$+r&!y#;!vM$3!vH,f!sJ%<O7!#8p~!#8p~!#8pB!#3%6i!$97$2S8g!v|,!$Q4Vv!$Q4/!~yG8!$,L+!}kA!}P%!%E;$!%fI+Uf!~k-!#Hh$1129f0!|p%!$_r$!|Y\1Q12!|Y$!#:{%!#<E%2Q8f!|M~!|MiO6i2q2R!$nB$qi2r2R!#K}$r!#V?Bi2s2R!#Vk$s!sR?!#y^$t3Hb!uU%ti2u2Hr!s_$ui2v2H!#b,$v!t?C!#Md$!sL%i2w1x!sQ112w!#X'7!#S>@!#OY/!#S>7!sH/!#S>FEO!#S>6!#TN/!#S>7!sH0!#S>7!sH0!#S>4!sE0!#S>PF!#S><!vdH!#R[/!#[&%G!vC?F!vC8!wS0!vC8!sH0!vC8!sH0!vC5!sE0!vCQG!vC:Q!#U$$!vCDH!tI+H!z%:!sH/!z%8!t3E!#V>/!t38!sH/!t35!#N|,IO2S8hf0!t>@K!st+K!t>:!sH/!t>/!sK$kQ1uf1!&,O-8i!t50!#X&%L!sk+LQ1z!t57!sH/!&&',!uE,M!&/'+f!&-i/8j!t@0!#XC%O!sv+OQ!&%$$4O1Q1y!&/4%8k!tS7!s[/!tS/!t,-5!t,%P!sP+P!t,&5!t,%5!t,%l!t,7!s[/!t,'Q!#Ub$!t,'7!t,%R!sP+R!t,&7!t,%7!#;H&!t&3S!sX+S!t&+fif9f5O!&1J-!#Vi&!s0'y!#Vi'56!#Tn,!%Sg'p!#Uq04!#nU-UQ3p!$0y'Q!%x6:Vp,2WAQ2Z!tm&V!%x17V!%THE!#Bc4!#B{$!#Bi~!#BiH3QfI!$,:0mQ4afJ!$,:%n!$QcB!#K\,!s%1!$Q`47YO3S8o!$QG77[Q8o!$Q<J!%K=$!$PF&!%Jn,S8p!%KH:!$Q<%5Q5rO4S8q!s]1rf3!sw's!s@1s!$Q?]!$PFJ7fQ5}Q!$Ou,S8t!#~nY7dQ5!$IqE!$%^Q8!#RZF60Q6<O3S8u!$Nt/S8v!$&A=!%GQA!sr%!$Nw0!uQB!$Nrhx!$Ng'!$Meig!$LW/!u;D!$N+Z6F!#LBGu!#LB+!z`H!#Xt2]O3S8!$P&'8x!$+@~!$+@7!#40F!$ME'7Q!$ME'8O2S8yf5!$@?-zQ11Q6ff9!#CY&f;Q!#Y?$4f5O2S8{!%8P&8|Q11f<Q12Q8{!$+W'12Q2a!t$%}Q12Q7Hf:!#8u%Uf:!$M;$8~!$MO$!t^$:!$M8$90!$,-$14!tp$f9f:O2S91!t9$92Q14f8Q7pO2S93!$+V~!$+V>!#jc%xf_!#[E$!uO&6C!s:&O!$L[&!s5'S94!$Lb&!%gL'!$Lb/yf_O1!sU&!$+a'!t%$f?fSfUfxp+01lp+020p+024fWO!#Ql$!#S+:!$+?4!#QN$!#Qx$!%lF%20Q2t!#Rp&!$'?~B!#Rv1!#RpLSO3!$iT~!$iT~!$iTM!}e<!s%/!#>{2^!$C=0XO2S95!$ih+5k!$By/!$Cq98KO1S96O2S97!sB&!$Cz'!$EK5^!%e_2hQ8EO3S98!sZ'HQ5jO3S99!$EV&!#@OJ!$j83rO4S9:!#@d-<!%4z-!#@a2!#@['!s6&iQ10f;O2S9;f9!s_03!s_1!sO$:O2S9<!$k6-f<!sG0<O2S9=!tQ1!#A=~!#A=%6=!$j]<cO2O3Q7c!$?7'!$jR[!$a[C!$kv&6J!#4~$>Q7CQ5|!#;x5!u|P!$I6J!#D;$!u|/5|!tc,79!tc%?O3Q9>!v+e!wWA5!#A7/S9@!$D{0!#E3h`!#E3G!%dQ&1aO2S9AO3S9B!#E>09C!#E>=!%a#;AO6S9D!%X~d!$ni$D!#DZf!uh&!s+%UQ!xZ$!%_M%q!{m$!#DxN9@!#G5f!%[N$EO2S9E!$o%+!%bD'9F!t3f7fQ!%Zt&9E!t$+G!#HE`c!$o+09H!|6x<!#ml/S9I!#GtF9B!sV+J!x6-!|L;!swE!y&,!ziF!t|-K!%\`:!#I>li2x4__x!sX%xi2y5__x1!#jQ$yi2z!s5$!#l@$zi2{!s5$!#W7${!#Iy_!s%/!#J,'9!#J,+<!%@Y$!$pI,f=Q14f!&,_$O2!$O^+!s['2o!s[$=!$p~06mf@!#J\'B!#Iq%7f8O2Q6?O2S9LO!%Za+f7O2S9M!$Ok%12f7Q6C!#JO&Q1UQ6Tf?O2!~L$f7!#K#'=O2S9!&QA$Uf?!%[8$@!#K-'?!%Bv$@!#K''?Q13!$6E&f>f!&01$f;Q1Uf>f?O!#k%+4f<!t&%O!sP%<O2O!%[Ph!#KNZx!s+$y!s+$z!s+${!#KfAU!#Jo'y!#KM&!&QZ,O2S9QQ!#K_$3vQ4KQ3qQ2p!#Kh,[!#KqD2wQ2u!#Kn&7fKfSfUfhfi!#Kv6!#JT$!#w|L!#Kv0!w[$!#Ky%!&9A-20O2!#L0~!#L0e!u2+1V!&;M1V!u2$f!#dY~!#dY~Q3RQ8mQ4aQ!#dAD!%6{M72O3S9R!$h}$9S!sH&9S!%Y&,9TO3S9U!#Jf=7!%5l/f2Q7\!#JQ,7]f7Q!%5f$S9V!#cP~!#cP'!#=f%aQ76!#Ex,S9W!#E{}!%Vu'9XQ7eO7S9Y!#E~p!tSAP!#Bs05y!%x7_!so,68O7O7S9Z!#CnCX!#Bafc!#c}4S9[!t$g:!#Cc'!%9=+9!%xf`76!#Cc1]!yvZ7?Q6;O7S9!$k++!$jFQFQ!%Z_2!#Avo!$iJ<!#3}F!#A/'6Q1UQ7lf3!#d+,9!'C/&2af4O2S9`f8O2S9a!$$l+2!%[I$9b!#c]$!#@T&!s:$cf;!#c5$dQ6f!#?q%8!#@&$9O2S9e!s:+1ZO2S9f!s=%g!t`&8!#d8%h!#@6%8f7O2fAO2S9i!%up%4f8!%\8S!#?k`!$ie;f!%\h+!#d7$4!s0$Q9PO2S9jQ9QQ12Q9PQ7WO2S9k!#d73!#?M8!#e3+!#d0{!%]D/20!u2+0!%]D1!#?=~!#?=^!#>s~!#>s~!#>se!#>9,!#=UD!#<QD!#;]D!#9bf!#9&D!#8JD!#7uD!#7V_N!#7V~!#7V_9_Q9aQ!#6P$9eQ9gQ9hQ!#5f0>O2S9l!#5i~!#5iP<!#5i&!#5\$!#5Q~!#5Q[<!#5Q3>!#5Q~!#5Qj7OQ7Pg02=M!$g:4Sp,2SFf1f=f0f9O9Q2\Q!%^D%x!$c5/!s5%Q1y!s<&7T!#UU'2!%C@+2O3S9mQ1x!$c[&!sb'>!sb%!s<%!%D3'!sU$nO!$76,!sA+3O3S9op+01Z!w7'1Z!t7,!sE$p!wD%!yX%9pQ1xf?!t/$!#8;~!#8;~!#8;I!~S910Q9T!#s3E3Q5t!#OD,9:!$3u-!&X`$!s\68!%^{$!#sf'!$4m/!#r9~!#r9D2!%n,$9q!#r<0S9r!#IDY9@!$4qG!#dRE!%YZK!#k'D!#j@D!#i`D!#i3[7iQ68!%7k\;Q!%X7~!$1[7!|:D!$1R08y!%Wg-S9sQ11Q7m!#K2$t!%WG$4O2Q!%W5$7o!#{I$uQ7qQ!%Ve$7s!#dh$1fBQ!%VS~!%VS2!$0F5f!%VG0XO3S9vp+02?!#:Y'?!#7=%d!#7=$d!$G?$!#<aKdO1!#71+!t-$w!s|$!%V=%}p+021p+025p+029f\O!#;+$!#<qL!%V=BNO3p!%7w%!uH%5!t_,N!%V=&S9x!%V@~!%V@2!#=6$!#=0Lp!zi$Sf0O1!#;o+?!wX%!#:f$9o!#:k~!#:k~!#:ke!#:nM!#:8-!sC15!$,g%!}~$yO4!$-[1!#;K,9!#:x&t!sJ1!#:xD!#9^^!#6T/!#9^V!$$R$!$gv+!#9^~!#9^~!#9^$!$H\B!%Ie$!#{>'!#:0[4zQ6F!#:0~!s+$x!#:6V!#:9-8!#y^+9O2!$Db-!$D_%!$AC%8{f2O2Q!$D'$!&Tr$ZO2!$76$z!sG$~!s3%{Q!$Cy$A!#Ol$9!$\{+2!%j/$fC!#:Y~!#:Y6x!#:_8!#:E%9w!#Jd%xfd!#ON$?!#:FKy!#:}$!s`,Q9v!#:@<!#P3R!#:@0!#9`~!#9`o!$mN,211000!s'$i2|1!s{%|!sQ$m!s+$!%i4&!%hp1!%ha$W!#NU'WQ!%hR17}Q!%gb\81Q82Q83Q85Q86Q8:Q8;Q8<Q8=Q8>Q8?Q8@Q!%cl~!%clU8CQ4aQ!%cTD!~R?!s%2!'-A&V;S9|!%aL3!%aq'!s%796O1S9}O1S9~O1S:0O1S:1O1S:2O1S:3O1S:4O1S:5!$cA$!$Ey,:3O2S:6!s:12O2S:7!tL,8E!$EA&S:8!#z&,l!$Fl2:!$fM$:9!$FW3!t#%0O2S::!tQ29~O2S:;!s:&!$H1'8GQ8H!$Fc+!$Fe%O2S:<!#{9%!s/+!t`+!$H2-95!s[+S:=!sY'!s/'9|Q!uA8!u13bQ!t~-!tj+7!%hB'f!ts9!tp<!v#&4O2S:>!s:'!w-':7O3S:?!v[3:;O3S:@!uZ6!vH+5l!wh,AO!$K\:!w',!sj471Q5e!u;0!vP3!s/+!su,!u7'!u%+::Q!tM%!w?+B!sd'B!%i40!s$5!#C~=5r!&Z:2!#Cx/6!s6'iQ10f>O2f>!#CU0!$L919y!$L41=O2S:C!s\1!$L419=f:!tQ-7Q9;!#XS~!#XS'!&/9$!$Kf87Q1b!$nL%66!$HeN!taa9A!ta69>O3Q7f!$J;~1!%4-&9?O!$?ZF9?!$M[~!$M[4!v603Q9?!$M@~!$M@'!&z'+:D!sVBYQ!'#]'2dO2!v6L!$MrS!$kD>!$-HE!&5C+:EQ!$M>H!$0es9A!yzH!x\%9A!#bv&^O2S:FO3S:GQ!&>EH!v-F!tZJ!tA&!x~'!$PmdNQ4wQ:F!#PvI:D!t<a!'1?,9A!'1?$:H!tJJ!'1<gBO6S:I!x^G:HQ6MO3S:J!u&$U!xSg!ub,!tm:CO6S:K!xDd!$;t$!$4o+:L!w}a!$6h$6!$7j+!$;[':M!t$f6Y!$rW$:!zK$!&o^+:O!t'a!$7m1:P!suC!#VlQ!#3;G7_!$YO2!s^@!#XY$:J!~?,6!#9NY6_!t8G!$wX6!u}t!%}Y'3@!$\V3S:QQ!%}Z>!#Ze~012y!s+$!+YK${i2}5__x1!%D%$}i2~!s5$!'3F$~!s+$!$V/f!s%%!$V56>O2S:R!$V8/!$<S0:Rf;O!&Gx213f=O2Q14f=!$V]38!$V]+4O2S:Sf?O!&H`5:O2S:TQ12f:!#>v$!$Vr&CQ!$Va&9M!'29%!$=V-!$z-,f@O2S:U!&I8+Q!$=e$!sI&:U!$UW$!s4%6kfAO2S:V!tN&>!s=%!'47$=!'47%!tQ&!%TH%Q1Uf>!'0W$:W!'44+!t9-Q:WO2fK!s:%!ut$D!$WR%!tp$C!#^}$D!u%+C!$X%$D!sU+C!$>t$:X!vw'!sJ$R!$XM&4f@!tV&C!tV&Y!'2/$:ZO!$?,-!#_`%BfA!s\%AQ1UfB!$Z5$!t}+!so%A!&$^$:[!|%$!&KP$4fB!xY$[!&'-y!s+G!$YRl}!s+$~!s+$!$Y^8!&'>$!#p9'h!#p9$h!$,@$!%;p-!y6%x!sA&4KQ4;!&'l%|O1Q1i!#aqC!&'{'!t,$!sq&p+02CQ7wf@fF!&++%^fvfwp+01Bp+01Ep+01Ip+01i!#b9+p+02=f_f`O!%Pn$!&+CL!#b@/!s+$jQ!&+C028O!#uV&8Q!&+80!&+2~!&+2P!#c3R!v9%p!ua-R!#bN2!&'z':\eQ:\!uP%SQ8UQ!&'^$!s6$Wi302F!u0$30i312NVpB013!#c+$u!%S8G!%S^O!%SYE!%O+,GO!%O+6!%Os/!%O+7!sH0!%O+7!sH0!%O+4!sE0!%O+PH!%O+:!uR2H!uR8!%O&/!uR8!sH0!uR8!sH0!uR5!sE0!uRQI!uR8Q!%O'$!uR-I!uR8!%PI/!uR8!sH0!uR8!sH0!uR5!sE0!uR4!tp-J!tp8!&$p-!tp9!sH0!tp8!sH0!tp5!sE0!tp0Q8Xf0!tp,L!tp8!&%a-!tp9!sH0!tp8!sH0!tp5!sE0!tp11|Q7OQ7O!sV$!&y:$Q34O3S:!+sq&!$,S'0O3S:^p!%Qj1!$,V'!sE$_!t#%!y^$n!%SP,OO2S:`f1!t8&!t'+!sv%Q!sv+QQ!si'!t_,1!t_$!t\'Tp!%Qb1!&yX$!t:-SO2S:a!%Tg$7Of3!se0!uC'4!&_/$U!so+U!u@,4!{s%g02>fp,!+Uq&f5f1O4Q!$C>-5O3Q7R!sP$@E!sP-6f2!sP%13!t@,6O3O2Q56Q2tO!+#302nQ2t!&W3$:bO2S:c!%Qf%4Q2tQ1UQ:c!%RR+!#sl%!%RX9Z!%RX1Z!sp$S:d!t\$!%R[,Z!$013]!tS,!$\'$3!tT%!&\m':b!$tM0S:f!#u7~!#u7?3k!t|,g!&^/+!vM+1P!sF,h!$:@,:iQ3s!sA,j!&]u/:hO2S:kQ14Q:h!w8&S:l!sa'mQ3y!sa,n!&]l/:hO!#I<$h!&]l0:oQ3}!s[,p!&]8+:b!&]f-:qQ41!sN,r!sN-hQ2t!sN,s!&]Z%!sQ+teS:uQ:t!#xBz:lQ5IQ3wfP!+#y$:vQ89f5!#x>&aQ5KQ3bf8!%W:%^!%W:/:wQ4ef_!%W:$:x!'%fG!#po1!%=w'!&\a'71Q!'Kn/S:y!#po&!s/J!#q;4!'%k:!#pu25Q5q!#p\0!s?,pO!&%<\:DQ7@!#c2b<Q4wQ6P!#V7'z!#c5~!#c51!#fz$39O2!#c=%{!#c=w!';jB!#bz%{!'m8'!#bwi!uD+7e!#b\c!#`U$!%8WK!#\\9!#l\m!#\j%6O2S:|Q!%|VR!sd&7O2S:}!w3+S:~!tq;5y!u3o7L!u$17NO7S;0!$wg%!#aV^;!utG!'z:+;1!x:-!%YPo!'#xd1Q7G!%k\$2f3Q2HO2Q7!'iP,7!#\?0:Q!#Yv'8!#Zg$;2!#\?8;2!$;v$!#;C$9ff6!#Er/6!%Y2$4f6!#FX+f>!#F;-!sG->O2O2!%57'!#[r,!$<e$7f!+Ot$!%YIw!'#JPm!$M\$N!#H40!s6%4!s0$!#H4%Q!#I<,!sE1!$vV%yQ6zQ2e!#Yp,!#Z-'!#E;'mO3!%Ye/Nfcfgp+01Mp+01Pp+01Tp+02Dfpfh!$P@/!#YdYi323H!z]%3!u%'B!%Y{$i333H31!sA$3i343H3!{9$34i353H29!s3$5i363H28!s3$!{S$3!'iQ$!&_N~!&_NV!#ZBSi37!'lW%!uM%!}z%pQ:deQ:deO3!#HH/!%6F/ZO!+Jm,:b!'$S$;3!s7$!sW$[f0!#An%0g011BS;4Q10Q2w!sI$2f0Q2x!sG'fHQ55Q70O6S;5Q12Q55!sD$S;6Q!s]&!$/E$2Q2r!s~,fJQ;3Q6~Q2tO1S;7O6S;8!sK%Q;3O2S;9!#J30:eQ!#I[758Q!+Jb=!#Ia$:gQ:iQ:jQ:mQ:nQ:oQ:pQ:qQ:rQ:sQ!#F2$!#J,j5:Q5<Q5=Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ!+H_$!#GFy5?!#GF$Q!#G?$W!#GL$;:Q:l!$Tl$:wQ4aQ:xQ3bf9!#GL%f!#GL/;;Q4efg!#GL$;<!&}cP!$;b2!$<D'^!#Gg2!%^>'71!&|i,!#Gk&;!$:9&!s/K!#GkI!$9t%q!%wO-7!$8s/!'m=7!#G}%7!s624Q!+DK$!#H7[7e!#=lA!'G]$KO2S;!%\/0S;?!$5U~!#@[$=!%\26xO3Q;!%[ze:DQ5!u?$!$WtC!#JY~!#JY3:F!#JQ$;!$1Y&S;B!#JTp!%{NH;A!#JT4S;C!#JW_!uJ-DQ6;!#JZF!$'\D!#J0P!#HW<6F!s@;;0!'%8%!#Gf^XQ!#G9/!#GsF!#PY$xQ6U!{T-!$$v{!'#Xs1f7!#FK$!$#L1Q1Uf6!%<7$;E!$#W+3!+4~$!$#T-7m!#~N%f5!+B:$;F!$pK%2HQ6o!#Hq'?!#Hq+;!#Hq%G!#Hq9G!#}5$O2Q9{!#Hj/!#vD$f8!#Hj,C!#Hj/8O2Q9l!#~@$!#Hc3FQ14f9!#Is&4f:Q6u!%V}c!%/Ag!#I&$!s+$c!#I01w!#I0$XO2S;H!#I3/X!#Hl'X!#I3%S;I!#I6/!sH0!%As$;J!#I9+:kQ:h!#I?,[!#IH<wO3S;KQ:b!ss$f7f`fkfqp+0!#i6$Zp!'ht%2NfzfrO!#Fx$<!#EG,!#IO$!#IIM!sb$2i383H33!s3$8!uB&K!#Ee%6TO2S;LO2ei393H!t7%39i3:3H!#I:%:i3;3H35!s3$;i3<3H34!s3$!tj%8i3=3H!#Ia$3=!s+$!t:%!sK%!s^%!#J,~!#J,~!#J,7p!wY$i3!+rF&!vS%!sI%p!#IM%\Q;LO2S;MeQ;Me!s;,3!w1$?3SB!#Me$?i3@3SB!v\%@Q2uQ;7O6O3Q;5Q;6Q;8Q;9!#wr%25!&B$2]!zZ'1]!&B$+m!sR$4Q11Q2fQ2g!s[3a!s[+a!s[,0Q2hQ2ifyQ!,M2%2l!#J1l!#Ie~!#Ie2!#KEF!#jQ~Q5?Q:vQ3wQ;:Q89!#J&9;;Q4eQ!#Ij<!#9e?!&&M<8F!%]8$;N!#IU'O!#I1&!s/O!#Ju7!#kC$!s}&P!sY'!s//!$];:!#J?>tf3!$]56!#It/8Q5r!+8=2!#JQ'8sf8!#kd%!$\>~!$\>19q!$[~P!#HJD!%]tt!%s8';Q!$|$$!#FN\!sr-R!#FNJ!#nE~!#nE3v!#Jj%S!#j|I!#JgQF!#JgGS!#n=q!uD,!'JvH!$PDD!#K'D!$O4[!z~n!#nL%!$O@O!#nA,;T!#Lh;X!#nAu!tuO!+0s'O7S;UQ6`!#N'a9D!tDG!#nk,V!$QF~4v!$TE5:I!$Q;>!'Oq~!'Oq8i3A4__p!t0$3Ai3B4__p!t8$3B!#<zV9sQ9t!#MV+2Hf2O2S;W!%}X$!#NM%!s:%X!$Ni$Q;F!%,S%!#q=$5!#q=0A!#OJ+6!#OJ%Y!#OJ9Y!$LJ$O!$N8&<!$NI$=!s7-1!s7+CQ10f<!$Nx$!#Ov-!&#P'!#Ov+G!#Ov/!sG,!#qb$H!#O}5JQ9O!ti+!tG%R!tG%fL!$N#x!%C=a!#PH:pB113A!s+$B!%0$'aQ6x!vr%!#Pa&p+01A!#Pd$aO!#rn0!#H-'2a!#rn6!sE0!#rn-!xd&!'h3'0frO1O2S;Z!$Nm2;ZQ6!%1OK!#Q5&!u$/!t4+fBfkfl!'SU$`p+01cp!'S_%2Sp+02Wp+02[p+01Df{O!#Mo$!#QHe!s+$8!#K_+!un/1R!'7w$T!vF+T!wD$!$Nk'3!#st$:!s+$;!s+$!#Q?%!s+$!#Q8~!#Q8~!#Q8U!s+$!#Q,'!#OL0eO2S;[!#OO%e!#3V$!ys-1O2Q2!$CU'!'XM&!sW-!#P$&ei3C3FK!tR$3Ci3D2_HpB013Di3E4INF!$P5$E!$OaApi3F3cf!sS%F!$Oh>213!yT$3@!#Ra0!|Q,1\!#Qx'\!#Z1'\f?Q3!#ZX'6!#R|2!#52$S;]!$GK2!sK0!sr&^!$GN2!sK0>!sK%_!~S/!sH1!#\6%`O2S;aO2S;bQ2ZQ;^Q;af0O3O3O1i3G2H!vg%GQ1HQ;\!{D'!us><!us4!tZ&c!us%;]Q;b!s/$^Q;a!tB$_Q;`!tB&3!%9$$!t>&c!t>?7OQ7PQ7QQ!+Av2!#U\~!#U\~!#U\~!#U\~!#?iH!s%%!#Ti1!%3n-!#Ti/d!#T`&!s/~!s/[!%4U@!s$/!%Qa>!#VX$rf5!#VX,:!#Vd55s!s=/!&sP99yf6!sb-3!sz1!#WT5:Q9<!#WT2!#WB~!#WB$cQ!+Dy><!%4Z&Y!#yEd7!+ABH!#SQ:!#N>O;Q!+=v$!sE;R!#Rx&!&WNF!v_@9AQ!$G+-!#V>q!&XBG!wu&<O2S;eQ5x!#VI%!%/-g;e!uO'!&XKfNQ4wQ5!&u3K7!#[-k;e!#[-%f!wnx!%-AH;f!#[-r!uD+!%,{f;Q!&<c-!wcD>!wcaY!%+;/!#\&p!#Zg<!%1^9DO6!sr<U!s[;EO6!#Y|&S;g!#5,Y!t&:FO6S;h!#ZBF!%9_'!#Z?\z!tT;GO6S;i!%+:B!%+4{!$&NHB013A!s+$Bi3H5__p!&[v$3Hi3I!s5$!#F=$Ii3J!s5$2!s5$J!#Ape!&~w6:O2!+M;27m!#Zr&!#J=$;W!#YO$1Q;Xf!$KM'Q;F!#Zg%!&[^&;f<O2!%'F3;!%a5$O!%'>&=O2Q:TQ!#[\$:W!#[U'H!#S#&Uf?!#[U%j!#[U9jO2fIO!#[U+>!#[U$?!s7-1!s7+!ug$>!#[U4!%-q'!#[U+N!#[U/!sG,!uj%OO!#[U4QQ14!&\e&!s`%!s4%fS!%&T~!%&T$!%&B`!#[kS!s+$H!s+$I!s+$J!#[}'[!$+&+nO3S;kO!#\2/fz!#Z,$[O!#\/0[!#OH&2[!#\/6!sE0!#\/?p+01U!%'v36{!tS0!th$lQ!tk';k!#\\3k!#\\-!s|+!+0z4!#\oA!ue+Q;l!#\f%tp+01Op!$QF&Zp+01]p!+R+%2Mp+02Qp+02Uf}fuO!#Xn$!#\mu!v&+a!$TP,!w$$N!u4,a!+RE/!#\s~!#\s~!#\s~!#\s-9np+01_!vg'1_Q9m!v]%S;meQ;m!u\%li3K4Hiv'pB013Ki3L3!s3'!u;$!#WD'!%j9=!{v+1[!%j92!#Wz-!$-L~!$-L~!$-L~!$-L~!$-LL!s%2!#Ud$!%dg7!#Wn/n!#V6&!s/4!%l24:6!%go':!#Xf&!%g5%1O2!%k4,F!#V^'!%hn5!%eJ'@!si09}O2!#Yb&EQ!'2<3O2S;!,p>&!s/K!$/pU!#WT%<f6Q9=!%dr,9;f=!$S>15!'LdB7Q:CO4!s^/f=!#YM-9y!%eW~!%eW77a!%e?~!%e?3:F!&@O<FO2!%eGi6XQ!$Ut~!$Ut%!uB0!$UiR!#OzU!%gP$!%]SK!srF!$YC'!ugI!,wB%!$3z+pO8!$XL^!,`50!sd9!$4]D!$7Gs!w$,!#W[E:FQ;e!#\@n!tL,!#\@k!#];+!w3C!$8HC!$[Qr:IQ!$Zq>;D!#ZYI!%a%D!$7'~!$7'+!#X7[;hQ!$2c]:QQ!#W/DO!#W7~B!%\E+!s+$}!s+$!#WIS!#@ve!#Vt6=O2S;q!#Vw/!sM+:Q1UQ;qf9!#W</f?Q14f<!%\O3<Q1UQ:Sf>!sT/2Q13f<!%<K,f6!$Yr0Q!'4J$!'3d$f8!$~1$!$4J-!#VJ+?f@!#W|5?O2fF!s9$:VQ!'4+$!$4S$B!$4S0KQ12Q:Z!%[q4Y!$2P$O2Q:!-`y$!sa$Z!&;2%!s7'1!s7+!uc$B!#Wm4!%[&'!#Wm+R!#Wm/!sG,!#Wm$!%RC$!#Wm0UQ14!%[h&!s`&!#Z$$B!u/$!%[c$CO2fWO!%[S~!%[S9!s+%!%[Yr!$5<\XQ8QO2Q;HQ;IQ!$]z'!#W<7R!#W<32eQ87!%\'-!sM&!#Ve,!%\7C;K!tU%7wfBfHf7f`fa!$^a&Lp!%%1&!$^k1>p+02Jp+02Np+02RfzfrOXpB!#Vix!%\7$!'y_'2K!%\70!#VU~!#VU~!#VU~!#VU-!+dy$7y!-rp$!$/1-!s@&{!}|%O1S;reQ;r!+eo-R!sZ3!%]o&!$//0!%]n0!%a}$Wi3M3HI!$3e$Mi3N3HI!$_f$NpB012u!s+$m!%]VGn!$4l<i3O2N!#9X$Oi3P2Hi!s2$P!sX+1!s~9!&W;$!%Yg?J!%Yg8!s[AK!s[6!%V[$!sX;M!sX0Q!-yn7!~Y$4f1!,vl$;sO!-yn@!sn$4f2!-yn5!sO$!$:V+!t$,!+#Y'!tg+NQ2s!/2i$O2Q:`f0!tg6!v/$4f3!-wb'!td>4!sR%4!tdF!sQ+!td5QQ2sf4!td&!s]2!&^l$f5!s]6RQ2s!/3Q$Q!%Vp$!s]-7!s]%7!s]6UQ2sf8!s]$!#_6$2s!+%Q$0Q1A!/1}&1O!+>q$!%v\$5!ul'3!sS&!t+$!s_+!$s#$!vh5!'/T$f:!vhG!$J=+!vh2!t`&Q2s!+Yq$f6!t53!'Kk+!t5$g02Acf<!+Wq~!+Wq~!+WqLf`!uh$f`!v%,T!+W]S!&{~1!vu-V!'JT~!'JT4!+W\~!+W\~!+W\y!+KS2!+KI-!#NiO!#~L93!+WIGg01clS;!#YF$!+Va$9O2S;uQ1DQ1dO1!,'1+;v!#Ov,;v!#NwG!+V_'1f1Q3BO2Q;s!#FQ3!+Ux%!zV+`O2f`fTO!-,:$!{P\4fV!|M$!{J~!{JeO!&-k$p!#=q'!#6=:<!#5Z$<!#6=5!s\>!#}[+!s\0!#6q,=O1!+?,$!sf8!&tK$f?!sf+Q11Q!+@_%!+@\&!&&|,!+@V%!t'+A!t'&!+?w%!+?t&!#O9$4fCQ!+?[$fvf5!/GP1f5O1Q8lO3g02I]fE!'{H~!'{H~!'{Hf!#p8';N!#oz%w!#mZ&w!'yJI5p!-^^1!+:p/8r!$Fj-3!$EhP!'Tm[9X!+9Ju!#d~E!&L&'!$uD?:E!$toI!'Shb!tb%Y!#dAI!'Ax~!'Ax+!wx;K!,_,0!#k7$!#`\}!&=EZ!$k3-9b!$75&9c!$jw%!%;9&f6O2Q9zQ!&q8&!,\E$8!#\s,3f9!%9l]!$hJg!#D8$iQ!&6]$ZO1Q1yfZ!$fq$!$h<%;x!$1C3x!$fyM!/f&'!t-%fi!&qF$p!&6;&Hp+028p+02<p+02@fU!,\#S!+kq43f_!+v3~!+v3~!+v3~!+v3~!+v3'!#9iJ!'hH'!$%['7[Q9RO!+4=I74f2Q!+MQ58q!&gR/8Q!+L|H!+L'[!#6~@!,t}$!&L>';y!+LXx!+,]?!%lzA!'+}%!-Zf'!#:4E;y!#9@d!tb@8w!$PNP!+K@]!+%>/!tcAc!vG1!#::~!#::Z!+J6$7E!+J6&!+Is0!+hs&9`Q9uQ12Q;Ef:O2Q90Q9!#o~&8!+w],!#:=X!#:7k2!#9&'!#9n$!+I7$Z!#9}&!&Ig$Z!#lh&!#:%8S!#:o%!#:}'!#::&!#:#2!#9z1!#8y$!#9z^Uf_!,$a-!#<1+!#:6~!#:6~!#:6~!#:6~!+}7&!#9v+!,1C8!#L:&!%fR0!,1UF!%43m8`Q!&$SR!$6S%<Q6M!$6S+!%75-!#9E98aQ9IO!,1NTY!#3{01Q12Q8d!+~}/3Q6LO!#{Q12\Q14f1Q8e!}u$f4f1O!+1k-!#3=7f0!0's,z!%+a+ifa!,1Ha!t]%_Q2{!#3T%!t5&f_O!,#k~!,#kg!#w]$!#qn$!#s<$!&Qlm!'8=8!sF$4p+01V!/Cu$UO!-ow$Wi3Q2N!t-$3Q!,%;C3R3H!/k+$3R!sS'1!u%?3!#te6!u%511!u%:!uI'!sFv!&HE,B!yH$013@!s+$?!uQ?!#xX$S4FKB!#xY$Si3T4VSZ!$bH$Ti3U4INF!s4%U!vpEV3cf!sS%V!%-Q@2Wi3W2A!{5$3Wi3X2A!$R>$Xi3Y4VL!&&^$3Yi3Z3VAB!sy$Zi3[3VIM!s3$[!t[E\2R!%0,$\!#yeBi3]3UZ!$d}$]!sSE^3UZ!$eC$^!v{+!sS<_5VLOC!v3%_!t&E`3FK!#{w$`!sSEa3FKR!sS$a!sSEb3TOP!sS$b!sSEc3IN!w<%c!sSEd4FR3!v/%d!sTEe4AB4!}f$3e!sTEf3A!xm&f!sSEg3ALS!sS$g!sSEh3ALO!sS$h!sSEi3A!uX&i!sS?212Wg02EKQ1DQ1>O1S;z!0MY&2g02F5f2!#@?-f1Q4bO1Q3bQ!#p7n;p!#=BF!#or$;uQ;z!#=B,S;{!#^5+{!#=#BQ1!#|Y$!#|B%!$%A,@!#<?2f0f6f5O!$1K$<i3j6__sat!$,L$ji3k!s6%!#46$k!s<%O2O6O2Q1Mp,2WM!0Pg%f0O2i3l1X!wV$lO4i3m2HC!s4$!'Ip$!#~%%g02G<p,!0SZ-Q!0SU&p,1mp,2m'O6eo").
Qed.
  End Transports.

  (* ------------------------------------------------------------------ *)
  (** ** closing MemInvAc after an arm                                   *)
  (* ------------------------------------------------------------------ *)
  (** the caller re-establishes what the arm rewrote (V's cell record, the VM state, the scratch layer, the stdout FILE)
      and what callees may change (mem_inv, the stack, its shadow) *)
  (** Orig/ r3: proved once for either footprint; [minvc_close_armA] (as it was stated) and [minvc_close_armLA] (an
      arm that writes its locals) follow it *)
  Lemma minvc_close_armGA : forall loc F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmGA loc F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s' m' c'.
  Proof.
    intros loc F RNG d d' s s' m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' HEQ SZ' SCR' V' REL' WF'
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
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** the statement as it was *)
  Lemma minvc_close_armA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s' m' c'.
  Proof. exact (minvc_close_armGA false). Qed.

  (** Orig/ r3: the same close for an arm that writes its locals *)
  Lemma minvc_close_armLA : forall F RNG (d d' : DS) s s' m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmLA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s') -> psa_m s' = psa_m s ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc librep hp AI glob_shzA F RNG d' s' m' c'.
  Proof. exact (minvc_close_armGA true). Qed.

  (** r6: the footprint half of penvA is a list of rng facts, so it carries to a larger footprint *)
  Lemma penvA_rng_mono : forall RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG'.
  Proof.
    intros RNG RNG' LE (RB & STRS). split.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rrng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RB].
    - eapply Forall_impl; [| exact STRS]. intros p H.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact H].
  Qed.

  (** [presFA F (winVA F)] from an arm footprint of the [warmA] shape *)
  Lemma presF_armA : forall F RNG s LA LBL m m' W S,
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL m m' W S HP AOK MU WM WA SI. fold (LBa F LA LBL) in HP.
    eapply presF_armA_core; first [eassumption | reflexivity].
  Qed.

  (** Orig/ r3: [presFA F (winArmA F)], the contract's window (the locals and V), from the footprint of an arm that
      writes its locals *)
  Lemma presF_armLA : forall F RNG s LA LBL m m' W S,
    AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmLA F W S -> scr_ivsA LA S ->
    presFA AI F (winArmA F) m m'.
  Proof.
    intros F RNG s LA LBL m m' W S HP AOK MU WM WA SI. fold (LBa F LA LBL) in HP.
    eapply presF_armLA_core; eassumption.
  Qed.

  (** r5: V's hull rides through a step that keeps every client address (a destructor's [presFA F (fun _ => False)],
      kill_postA): the hull lies in target_run's fake frame, whose shadow aclientA's last clause keeps *)
  Lemma vhull_presFA : forall F RNG RNG' m m',
    actx_siteA F -> presFA AI F (fun _ => False) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    vhull_okA RNG m (V_A F) -> vhull_okA RNG' m' (V_A F).
  Proof.
    intros F RNG RNG' m m' AOK PF LE (VHW & VHR).
    split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).   (* Orig/: 2048, fk_fsize_2048 *)
    assert (FR0 : 0 <= ac_fr F).
    { pose proof (FKA _ INF) as FK. clear - FK.
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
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
      - right. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)).
        split; [exact INF|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. lia.
      - split; [cbv beta; intros []| symmetry; exact EX]. }
    destruct (PF _ R64 CL) as [_ WV]. apply WV. apply WH. exact Hi.
  Qed.
End AMinvA.
