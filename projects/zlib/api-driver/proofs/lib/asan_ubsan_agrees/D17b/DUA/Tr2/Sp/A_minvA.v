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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_minvA () := KReplay.lz_vm "#$@2I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s`>t!sB<3addC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib8RunConst4ATOP!uR,4Init5Logic2or00C;!t3Z4D17b3DUA3Tr28ArmStmtA5ac_fr!s{r8A_FK_LOC!s~r3V_A!syr:actx_siteA!w:83and00!wU9eq!y}>6modulo!wuvsp!z~@2!sD=8positive!sKI3!u3v!v0t;ARM_STACK!y2t5ac_ab!~Q=pow!veG1C4!sh&5Lists4List2In!yk29Datatypes4prod00!#3U[4Spec8AsanCtrl4apt!~?s6ac_buf!y6w!w6>subC<!t@g5AsanW5ABase6al_top!uAr4ac_L!t{u4ablk!s}u7al_fake!t$o;AFake_iface6FAKESZI!x'vblock!#;\x!w/xb_addr!t$ysize!#:H9x00K!wD|1!t%xkind02!zQ{8fk_fsize!yPr7A_V_OFF!#B0tV_SIZE!#9'<list00K!sFA2!z8u:AMALLOC_PC!tKB1!#5gvl_U!w2i7LayoutA8amem_rng!#@7ratraces_okA!#JH_5Frame=disjoint_from!uyjShadowA9s!s-$_of!#F]<of_nat!tFq4nshzK!#Li:1!#Mvh7ATOP_lo!stohiC>!v#g2Sp7A_minvA6AMinvA:Transports=stk_sh_bounds!w@q3SHB!#BW<div!|rq:HIGHMEM_LOC!x]78eq_ind_!#;oi!vu-;div8!va'!ug<mul!tf85proj2!xZ~!xZ':l!xW,!uys?warmGA_!#3G&!u`86!wH%!tKt=!#3a'_div!}:\6Common7RunDraw:atop_range!xC<>pow_pos_nonneg!#A_74True!#U'=:pow!sf&!#O;'9micromega9SatDivModCZ_div!sP&!sWJmod!sW2!tT;7div_mod!x#83no!#]<<=mod!uz$!yq$!sMAneg!sM25!u'$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!w<=!#8,`9LiaTuning9zify_done!#9@8eq01!#A|;:comparison!xu>7!sL%eI!xA5:ZM!s1';!s\%!u@$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#Bx;3nat!sEC1!t5K4!sO67EnvRing3Pol01!#]P?3!t6K5!sOK7!w<N!u\76VarMap1t!tj8!sD,2!sD@1I!sD?!y075Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#J_<uni!t\?4kind!vD8!t|35!sJF4K!uHL1!yl>5PExpr!z`F3Op2!x38!sp2!{q=!v>%!uvG3!sj<6option!yF8!sl37!uJI!v<F4!sIE!v8F5!yo<8B!u&&!sH6!||-CZ!sT$Checker_sou!zL?bool!#R,>!sF$1!t@A=!t@0!sR6!}<&4f!|#5!#Cw%False!{|8!wR6!{_7!#3u:3!xqF6!#Lz;2C!#7X;fst!sC=snd!#F<~!#F<%5S_win!#]{uAIMG_HI!t$u3KLS!#K2t!#u]$SH_LO!t'~!v-k!t'-8nshz_val!#]]raclient!#q`r7winArmA!|>83and!#Cy=!#7:&0I45stdpp9bitvector;definitions2bv!#4=-!#@M3N02!#F?_3Mem2waC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:!vtc5DAImg5psegs!#];e7outsid!#e;r8ab3!#jf$!s~vsize!#3gt9in!#QV$s!t&o=AMalloc!#iJ$3aci!v0i5RTlsA8RERRNO_A!#3fs>!#W%%!y5'!#;Q&!#{g,9in_or_app!#:l<appC=!tir!#:l&blkA!#VP%!{n\DUA6ModelA5psa_m!|`f@!#fu'!vZ'!#=e~!#=e$Bwarm!#[v+_!#yzk!tD-:lib_arenaA!xA{6sfa!#w|q!}61:AI_aci_img!t3}9!t3&lo!xh~!xh'G!xh%!z%&_!#`J%hi!#JLD7!tl~!tl'D!tl7C!#=\?;bv_unsigned!#=Ec;wa!ss,!#:$p6presFA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size.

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
  vhull_okA RNG m v -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
  vhull_okA RNG' m' v.
Proof.
  intros RNG RNG' m m' v (VW & VR) WM LE. unfold vhull_okA, shw in *. split.
  - eapply wr_at_transport; [exact VW| exact WM].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VR].
Qed.

(** r5: a fake frame that holds V (32 + 648 bytes) is at least 1024 bytes long, its size being a power of two *)
Lemma fk_fsize_1024 : forall c, 680 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c ->
  1024 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *.
  destruct (Z.le_gt_cases 4 c) as [C|C].
  - change 1024 with (2 ^ 10). apply Z.pow_le_mono_r; lia.
  - assert (P : 2 ^ (6 + c) <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in P. lia.
Qed.

(** Orig/: in the original V = fr + 480 (ArmStmtA.A_V_OFF), so a frame that holds V (480 + 648 = 1128 bytes) is at
    least 2048 bytes long. [fk_fsize_1024] above stays as it is (it is still true, and callers name it) *)
Lemma fk_fsize_2048 : forall c, 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c ->
  2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c.
Proof.
  intros c H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in *.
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
  - unfold shadow_of at 1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.shr3_add by lia. unfold shadow_of. ring.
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
Proof. intros x y. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr in *. repeat decide equality. Qed.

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
Definition LBa (F : actxA) (LA LBL : list ablk3) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock :=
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
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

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
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** the stdout FILE and its buffer are client image ranges of the heap interface *)
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** MemInvAc's body, its witnesses as arguments *)
  Definition MemInvAo (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA)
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
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      /\ vhull_okA RNG m (V_A F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA RNG m.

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
    assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                    (LBa F LA LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & _). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact ABK|]. lia.
  Qed.

  Lemma blkA_disjoint : forall L RNG st F LA LBL m b1 b2, AHEAPa L RNG st (LBa F LA LBL) m ->
    In b1 (LBa F LA LBL) -> In b2 (LBa F LA LBL) -> b1 <> b2 ->
    ab_addr b1 + ab_size b1 <= ab_addr b2 \/ ab_addr b2 + ab_size b2 <= ab_addr b1.
  Proof. intros. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint; eassumption. Qed.

  (** a scratch block is apart from every other block of the list *)
  Lemma scr_neqA : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b (scr_tailA LA) ->
    In b' (map to_ablock (ac_lb F ++ lib_arenaA LA ++ LBL) ++ ac_fk F) -> to_ablock b <> b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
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
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *. lia.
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell psegs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell psegs m' a w v.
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
    (** Orig/ r3: [loc] says which footprint: false, as it was ([warmA]); true, with the arms' locals ([warmLA]).
        It is implicit: a citer's [warmA F W S] fixes it *)
    Context {loc : bool}.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (W S : list (Z * Z)) (s : PStateA)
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
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKB0.
    (* the wrappers first: unfold exposes the constants inside them only after *)
    #[local] Ltac nums :=
      unfold amem_rng, ablk, V_A in *;
      unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_V_OFF, A_V_SIZE, ARM_STACK_A,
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
    Lemma S_win : forall iv, In iv S -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= fst iv
        /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS \/ HIGHMEM_LO <= fst iv /\ snd iv <= ATOP)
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
      assert (NE : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf0) (ac_fr F)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0))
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
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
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
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in R1. unfold SHB, HIGHMEM_LO in *. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
      - unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia.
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
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#+G+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10Q10g000NS11g000jS12f1O2S13g001HS14Q!s8'5Q!sJ$1dS16f3f2O2g002AS17p,2rcO1!s7$3LS18Q11Q16f4f3O2Q16g003fS19p,1FO1g005;O2S1:O2!sy%6SS1;!sC%f4O2O2p,3AOKg007f!t&$!sB$2g009@S1<g009[S1=!u2%:5S1>g00:US1?!t0+;jS1@g00<HS1AQ!s%-g00<mS1BO1O1S1CO1S1DO1S1EO1S1FO1S1GO2S1HQ12O3S1IQ1<!uD%Q!u^+Q1@Q!s{1!s%'!sf$JO1!t'%KO1S1L!s2%MO1S1N!u:$=RS1O!tw%O2S1P!t0-O!u6+>gO2Q!uF'O2S1Q!sM'!uZ,@BS1R!sH,S!sH'R!sH+AW!tz'!uf&TQ!v4$B4S1UQ!s%,!sG,VO1S1WO1S1X!s7%YO2S1ZO2S1[!t-$=Q10Q1>Q!x<'Q!vN%\!vN&]Q!wf$BYS1^g00C0S1_Q1_g00CPQ10O2!s'$g00D\!tt+F2!u;&3S1`!u;%g00GGS1a!ue+!t5$g00Gdg00I=S1b!sZ&!uq$c!tD%JQS1d!wk$g00KhQ!sK,S1e!w#$eg00MBO!ty$f!s[%NaS1gQ1^Q1gf0g00P<S1h!t_'Q!sv,QQS1if1O!wp%!s0$g00RkS1jf!tU$O3pB1000i201bpB1120S1k!t3%TES1l!vX$0!uW$^Q1gg00T_S1mg00V:S1nf0O1Q!|3-WUS1of0!tU%!t`-1!|`%Y6S1pg00ZMS1qO2S1rQ!sU&2O2S1si211cpB0121S1tO2S1u!tI%g00[eS1vQ10!t6$\ES1w!|Z%\eS1xQ!s4$!u\$!{N2!yC+!s//AQ!ya0!|[$y!{i%!s$=!t%1!sl+!zC&zO1S1{!s2%|!sW$2g00^BS1}!u'$O3O3g00^b!xP0~O3S2!v}+!uU%!uB'xQ!sa+Q!sO%1!w_%`9Q!#4%&Q!ve$22!|U'!~C;!s%5!u|2!s;%zO1S23O1S24!ul'S25O!v5@S26!t]+O2S27!~z-!tt18!~E+!v:$aPQ!{x029O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2Gg00bkS2Hp,1Wg00d<S2If7!yM$eTS2Jg00f4S2Kf7f6O2O1O3f0Q1IQ2G!u0$PQ2FQ!sd%Q2If;O1Q2JQ2Kf;f:!sU,!sL$1<Q1QQ2E!sU-?!sU+?f>!sU,!sL$1<Q1SQ2D!sU-C!sU+CfB!sU,!sL$1<Q1[Q2C!sU-G!sU+GfF!sU,!sL$1<Q1]Q2B!sU-K!sU+KfJ!sU,!sL$1<Q1`Q2A!sU-O!sU+OfN!sU,!sL$1<Q1cQ2@!sU-S!sU+SfR!sU,!sL$1<Q1fQ2?!sU-W!sU+WfV!sU,!sL$1<Q1kQ2>!sU-[!sU+[fZ!sU,!sL$1<Q1uQ2=!sU-_!sU+_f^!sU,!sL$1<Q20Q2<!sU-c!sU+cfb!sU+!sL%1<Q21Q2;!sU-g!sU+gff!sU,!sL$1<Q22Q2:!sU-k!sU+kfj!sU,!sL$1<Q27Q29!sU-o!sU+ofn!sU,7Q29g00gGS2LQ1u!#<7-!#6q'O2S2MfAO3Q18!ud$M!|i$ga!#>5'!~sP!s%AU!s%:!sA>!s%5!#6,$2NO1S2O!#3X:P!s1,Q!sJ9!s$GS2R!#A7+O2S2Sg00ho!v9/!#AUD!s%S!uq=2PO1S2T!u-E!s$AS2UO2S2VfD!y'$!#=8$t!ye-w!ye+wfv!{q,0Q1sQ!#=^&Q1mQ1n!#>X$!#AK'of1O!#=O5r!s@'2!t3-{!t3+{fz!t3,!t&-3!t&23!t&<4O1O2fQ!s^&5!s^25O1O3S2Wf1O2!#@i&Q1iQ2WO1S2XQ16Q2XQ1j!s7$O2O3g00j=!#9{,6g00knS2Yg00m@S2Z!xe2DO1S2[O2S2\O2!s8$K!yE%]Q2I!#Fa-Q1NO2S2^O1S2_O2S2`Q11!sJ$!#Fr&1S2ag00m]S2bO2S2cO2!~O$`Q2c!v[,p+01B!v^'!s3$p+01A!~X,`Q2cg00o6S2d!#@e&aQ2ZQ1aQ16p+01Ep+01D!t}&B!wb%[O2Q2Z!sD$!s3$S2e!sG010!tQ1FO1f0O3i221zpB0122g00oTS2f!sj$O1!vb%g0111S2gQ2[Q2eO2S2h!sF%2Q14!t<%16Q2h!tB$O2O2Q2f!tw,F!sR+!tV'S2i!t%'Q!s|&ZQ2i!se&S2jQ2i!t&$Q2i!t$$j!t$1!~/+!sk2\O2S2k!~O/Q14!xY/6Q2k!sq1!w}+!t]3!#6f'!vf%lO2S2m!#LI,!t$$!#72'6Q2m!t#+g011N!#K9%2I!#7O+1S2n!sQ$Z!{D,!t+%oQ2YO2S2pO3!s^'!tV%oO2S2q!si,3S2rg011iO3Q!s0$3Wp,3locp,1Fp,1Wp,1S!xK&J!tg%!yM2Jp+01I!yM;J!t_&s!wu1tp,2WAQ2L!|_&!t/,2tO2S2uQ2^O2!#:=/!sI+O2Q!{%+2s!u_&v!s7$1Q16f!{B7!{y$J!ts;K!w0&!sD,O2S2w!tR$!{+'158S2x!vh$a!t:%f0Q2b!sG'f5!t]$l!t]&yg015TS2z!y#-O6S2{!y%$y!s_$S2|Q!sx&_!u4&2]f0!sx+7!xI&2^!vb&}!t'&~Q2zQ2^O1S30O6S31!sa%Q2~O2S32g0173S33!zc+<Q2SQ2VO2S34g018FQ1TQ1YO2S35!z4$2Q1TO2S36!v`$2!sB$!s?'ZO2!#O5$S37!s/'8!sN'!s\$9g018nS3:g019J!t&%f1O3pB0000i232Ha!uI$3S3;Q39Q3:!sf'ZO2S3<!s}%pB1!sI$=g019nS3>!uo+3?!sV&!y&+!x+%S3@!s4'}!tt'!tq'AQ3>p+01PQ2[p+01NO3S3BQ!sX,!xg$Q!xg&!s\'Cg01:_S3D!#Sv0S3E!u$'!#W0+3F!s:'!sH$G!s4'HO2S3H!t\1IQ3>!zK,R!tI$!{w03!|6&3K!sm&3JO2!t|/!sd,Tp+01S!{14!uw3L!tA$!#3z/3MQ3F!s{-l!sZ3N!sZ$!#54'!s[%O!uO'!#5[,!sj,\!sj3PQ3D!#Xc13Q!si'!#E8+3RQ!vQ,\O2S3S!sn1T!tZ$!#5+/3UQ3R!tJ-o!tJ3Vg01;PS3Wp+01W!s[&Xg01<1S3Y!#5_&[!#ZA$3ZO1S3[!s<%p+01!#>5$!#7U%!s7%!~u'>!s5,S3\!#X1+S3]g01<JS3^!sH/_!|K&!s4%!#Zi%!u`$!so$Y!s?&a!|t%3a!zD2bg01=1S3c!sS/dQ14!u2&2S3e!sz$!s7%!sz$Z!sM&f!|0%3f!sO$!sz,gg01=XS3h!sS/iQ3Z!v4'!uh$[!s?&j!vA$!sb'kg01>>S3l!sI/m!sb,!tP%\!s?&n!s3$!sd,og01>dS3pg01?@S3q!sS/reS3sQ3rQ3W!{H,]!sh%!{H3S3tQ!wv'!sS,!w?$]!|[1u!x8/Q3u!x6,!s3,!to,vQ3^!s>'S3wQ!ww1!t8,_!t=$!t81x!s\&y!x9&y!x92zQ3cQ!sL+{Q!x#1!t&,`!t/$!t&1|!s\&}!xA&}!xA2~Q3hQ!sL'40!x:/!t#,a!t+$!t#04!|]&42!xT/43Q3lQ!sB+4!xM/!su,b!sz$!su15!sY&6Q45!su,7Q3pQ3qQ!sE+8eS49Q48!xY$!~604:!xF-9!#A8,q!#e7/!sR%;!x%-4<Q3^!sG3=!x/04;!w`%4;!w`&S4>!sd'?Q3c!sd3@!wi0!sd%1Q4;!wB14AQ3h!sa3B!wH-o!vy0CQ3l!sT3D!sT,4;!#Bn,!sZ'E!v^&!s]2FeS4GQ4F!vd$!#7P04H!ve-!#Ey11!#7~34I!vg/J!vg$!sH2K!vh1I!vh&I!vh+L!se'M!vh$!se2N!vi1I!vi&I!vi2O!vi$!sb2P!vj-\!vj0Q!vj$!sU2R!vk-I!#:H,!s\+S!vl'!s_2TeS4UQ4T!vm$!#;s/4V!vl-!#He01!#<G24W!vj/X!vj$!sG1Y!vi1W!vi&W!vi+Z!sd'[!vi$!sd1\!vh1W!vh&W!vh2]!vh$!sa1^!vg-l!vg0_!vg$!sT1`!vf-!v/,!sZ,a!ve'!s]1beS4cQ4bQ3W!#C;'4d!v^,2^!#77,}!#7/$!sN+e!vZ/fQ3^!sA,g!vT1eO2S4h!vW$e!vW+i!sa'jQ3c!sa,k!vQ1e!vQ&e!vQ2lQ3h!s[,!#:r,2}!vK0nQ3l!sN,o!vE-eQ2^!sN,p!v?&!sQ+qeS4rQ4q!#5L/1GO2S4sQ!#?z'1G!#?z$4tO1S4u!#5b6gQ1G!#OO/!sk%vO!#Av$!tQ,w!#5j/!sL%x!#ID&!s4$yQ1<Q3S!s:$\!s:$O2S4z!sg'{!#5m/!sY%|!sS$!tt$2S4}!vx&1G!tJ$!wf$\!vx2~!#5x/!sl$50Q4t!vV'v!v~/51!#5x/!sT%2!sT,1\!#5x453!#5x2!s]%4eS55Q54!~10!sA%6Q!vz,?!vz7!sU17O!#IE$!tA,8!~90!sL%9Q!vo&H!v1$H!vo'5:!s\';!~10!s\%<Q!vd0H!vd&H!vd15=!~10!sa%>!v6,57!vd0?!~10!sT%@!vd-H!~155A!~13!s]%BeS5CQ5Bf4g01@QS5Dg01@kS5Eg01AQS5F!yf'O2Q4yeS5GO1S5HQ5:f;Q!s3%IQ4zfBQ5DQ5EQ!sW%!}l%Q3`eS5JO1S5KQ4ifIQ!s3%LQ4ZfP!s3&MQ4LfW!s3&NQ4>f^!s3&O!#B~72Mp+02LO!#De35P!#6l$5P!#3;&5Qfe!sr&RQ!#Hk02N!s[&S!s[&S!s[+Tf8Q3:Q39frf0f1O2i241!#R8$4S5UQ39Q3<pB1!s5$Vfs!uo01T!uo%6eS5WO1S5XQ37p-0p-!#du$!s%5wg01B2S5Yg01B^S5Zg01CJS5[Q10g01D3S5\!s1&\S5]Q!s%1g01E;S5^O1O1S5_O1S5`O1S5aO1S5bO1S5cO2S5dQ!sv'EZS5e!s1%FC!s-&d!#Cj&5fQ!t;$Q5bO2S5gO3S5h!sa+GBS5i!s1&kS5j!u5$@Q2N!wJ$!s_&`O2S5kO3!s\%Q!sW$Q!sR%!w7%l!sP'_O2S5m!sP,!s<%]Q!uC$2S5n!sc'!sX+^O2S5oO3S5pO3S5qO3!s$%g01HTS5rO2Q1}Q5Y!#gI$v!s0$g01I@S5s!sg$s!u4%I^S5tQ10f4O2S5uf2Q!s5%6O2S5vO4f1!sQ%!s=&5O2S5wf3!sf+J<S5xQ10O1f7!sP07O2S5yf7Q!sE&O4!s$%g01JZS5z!$#i%1K8S5{g01K\S5|!s;'LGS5}g01LfS5~Q5~g01MFS60g01MfS61Q!sQ&Q5}Q!sG$Q!sB$NJS62!sB;nS63!u&%OYS64!wx$2O2S65g01P<S66g01PcS67!sA$XO2S68!t~$QFS69O7S6:g01QfS6;!t27f9O6S6<O7g01RJS6=Q5~O1Q5{!sS7!s=:g01RlS6>!sY8!uQ9Q!uL$Q!uG%!ym$6?g01SPS6@Q65O4Q69O7O6S6AQ!tb'!sp?g01T7S6B!s1&ZS6C!t-$!v4%CO2S6D!s4'VO2S6EO3S6F!tO&!#M:+6GO3S6HQ6@Q6!|k&U=S6I!ss$?!sh'A!sU+JO3S6KQ68O3S6L!u,'8Q!vfB!xz9!vJHRO2S6MQ66!t['zO2S6N!tI&S6OQ!xW::O6S6PO7!tjDO!sHD!tu@!w?%N!vy'NO2S6QO3S6R!u'-U!v`+S!u0&!tCaF!t&$!u|,T!yLH!t{'!yB/BO2S6U!y/-!#xON!#x/DS6!z=$WO3S6X!tH'B!s+$JQ6UO3Q6GO3O3S6Y!uI$!sG%SQ6QO3!yu+!s$,g01U`!uW+60O2S6Zg01VBf0f2Q5Dg01W4S6[g01WTS6\O2Q1=Q!s6$X4f0f2O2Q6\O3dg01X`!uj$2f1O3O4S6]i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#jC$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?i2@4__p!t0%@!#=:?!#>y%f6O2f7O2Q3Zg01Y?S6^!#B=%6_!#BZ&aQ16f5f6!#@--S6`!#M/'f3O2S6af8!#EF+!t-&2Rf7O2f!$Cl$Q2Rf8!#D[%6f9!{o$!s{%!s7$8f9O2S6b!sT'16Q16f6Q6VO2!#o}$!$3h$!#oP-!s^$!so$!#d~0!s+>128!s+$9!s+$:!s+$;!s+$!#A7$=!s+$>!s+$?!s+$@f0Q2VQ14!#C9/Sp+02R!v11c!#7_%d!s-&eQ6d!#Tf+!sW$!sa$!#|1+2ZQ!s\+f!#cP$2!#C=$S6gf5fefvp+01Op+02Fp+02OO?i2A7__arith!y|$Ai2B7__sat57!s7$Bi2C!s7&6!s7$Ci2D2z!sT%Di2E2H8!s2$Ei2F3H14!s3$Fi2G3H20!s3$Gi2H3H2!se%Hi2I3H32!s3$Ii2J3H3!sg%Ji2K3H4!sg%Ki2L3H5!sg%!#ut&16!uL&G!uL&h!x?$S6i!#uA42G!u]$!#G,3Q6h!xe1S6jQ2^O2ei2M3H5!tM%Mi2N3H53!s3$Ni2O3H5!u%%Oi2P3H51!s3$P!tm%i2Q3H49!s3$Qi2R3H4!uI%Ri2S3H4!vh%Si2T3H4!u}%Ti2U3H45!s3$U!ui'V3H4!tB%Vi2W3H4!tB%Wi2X3H4!tB%Xi2Y3H4!v8%Yi2Z3H3!tI%Z!s+$Ji2[3H3!tB%[i2\3H3!tB%\i2]3H3!tB%]i2^3H3!ue%^i2_3H3!tI%_!s+$Ii2`3H3!tB%`i2a3H3!tB%ai2b3H2!tB%bi2c3H2!ue%ci2d3H2!tI%d!s+$Hi2e3H2!tB%ei2f3H2!tB%fi2g3H2!tB%gi2h3H2!ue%hi2i3H2!tI%i!s+$Gi2j3H1!tB%ji2k3H1!tB%ki2l3H1!tB%li2m3H1!ue%mi2n3H1!tI%n!s+$Fi2o3H1!tB%oi2p3H1!tB%pi2q3H1!tB%qi2r3H1!ue%ri2s2H!tH%s!s+$Ei2t2H!t@%ti2u!|,%!xa&ui2v!s7&!sZ%vi2w!|O&!sw%wi2x!s7&!t=%xi2y!s7&!t[%yi2z!s7&!ty%zi2{!s7&!v[%{i2|!s7&!uV%|!s+$C!s+$Bi2}2H!u{%}!|I21L!|I&k!#|3$6l!|I51Lp+01KO2S6m!|L4k!|L3n!|L'~3SB!uG%~i303SB!uC$30!$$c-z!s0&O6O3!$%+%2uQ2_!#7z%a!$$l5!$$a'2w!sO$!#~T$Q2{Q2|Q31Q3!sO+~!sO&!ue/M!ue&!$+7%6p!ue6M!uj$O2S6q!ue4o!#7;0rO2S6s!$$'+Q!$#E+34Q35Q38Q3;Q3=Q3?Q3AQ3BQ3CQ3EQ3IQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3TQ3UQ3VQ3XQ3]Q3_Q3bQ3dQ3gQ3iQ3kQ3mQ3oQ!#r{%tQ3vQ3wQ3zQ3{Q3~Q40Q43Q44Q47Q!#ml$4dQ4fQ4gQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ!#_j$4:Q4<Q4=Q4?Q4@Q4AQ4BQ4CQ4DQ4EQ!#jv$4HQ4JQ4KQ4MQ4NQ4OQ4PQ4QQ4RQ4SQ!#gS$4VQ4XQ4YQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ!#d9$4sQ4wQ4xQ4{Q4|Q4~Q50Q51Q52Q53Q!#]8$56Q58Q59Q5;Q5<Q5=Q5>Q5?Q5@Q5AQ5CQ5BQ5HQ5:Q5IQ4zQ5KQ4ZQ5LQ4LQ5MQ4>Q5NQ4iQ5OQ5QQ5RQ!#WJ&5UQ5VQ!#Vb,!#@Q<!s%2wQ5YQ5Z!#T&3!s%+cO1S6tO1S6uO1S6vO1S6wO2!sW06vO2S6x!s:1u!sK,e!s+$!#VR&6tO2S6y!#UG+kQ!#Tq+O3Q!#Tn8Q!#Ti,!s+1!#T0%<!#T&%:O2S6zO4f4!s7&9O2S6{O4f2!sX'yf6!sc:<O2S6|!#T[$f1!t<F;O2S6}O4f5!#UB+!#Ux&!sI&8O2S6~f<!#Uc0Q!#U\%!#S&PQ!#R}\1GO2S70Q!#Rx171!#LRI7Q10Q23O2S72!#R7'Q!#R2$7!#Lf'AQ2OO1S73O2O3!#RG,VO1S74O2S75!#KH,!#R?Z!#QQ8>O6S76!u=G1UQ23O1O2S77g01Y\S78Q6?!tf'!#PTC!t};A!#P>O!tY%WO2S79Q6QO3!vu36?Q6SO3S7:Q77!vUf!tb@5!#S^+2!wo$;!#SY'!w59?O6!vH~!vH&!#Y:+Q6KQ7;!u|f!#X%;@O6S7<!#X%~!#X%,79!#Us<MO1S7=!#UD,7>O2S7?O3Q66Q72!#X:gR!sr$9!srg75!#3\/!srD!#YMJ!#Wb1WO3S7@!#We5!s$,Q6ZQ6]pB21!#HY%!#DL$!#UN$8!#VB$!#V:$!#V2$!#V&$!#Uz$!#Ur%314__x!sR$31i324__x!sZ$32i335__x10!s5$3i34!s5$1!s5$4i35!s5$2!s5$!#W,$?!#VS$i364__p3!s@$6!#=9P4tQ!#V]'7A!#V]$f9!#tv'f<!#W2$!#VC,f=Q14f!$/#&Q!#W:+6f:Q1N!#Up$!#W'$5O2S7Bf=!#W'312!t#$@!sf0aQ6b!#Dh,!sl+6O2f>!#Wn6:O2S7CfC!#Wq';O2S7D!#Wc%>Q7>O2f?!#Wt'=!#X,$!s7$!u]$?Q12!$l%&f=f!sT0Q16f;!#X7-<f;!#X74=!sH$!#X7K!#XUk31!s+$2!s+$3!s+$4!s+$5!#Xs-!s8$6!#Xy$6eQ4hQ57Q4!#XP$!#wF'!$UP'H!#Xe72}Q6fQ6gfAf6f_!#XM1B!#XR'J!#XW$J!{v$A!#MV$!#Mb,D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!sb%K!s+$LQ11Q6j!xr$}!w&&e!s@$M!s+$N!s+$O!s+$!#V<%!s+$Q!s+$R!s+$S!s+$T!s+$U!t&-V!s+$W!s+$X!s+$Y!s+$!#UN%!s+$[!s+$\!s+$!~N%^!s+$!#U'%!s+$`!s+$a!s+$b!s+$c!s+$!#T`%!s+$!u&%!#by$g!s+$!#[8$!#T=%!s+$j!s+$k!s+$l!s+$m!s+$!#Sr%!s+$o!s+$!#cW$q!s+$r!s+$!#SP%!s+$!#cf$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$!#RJ/!s+$}!w<$nQ2~O2eQ2_Q30O!#58$~p!#Q:A!#Pr-8!#Pu%!%#0%Q28f0!|3%!#Q%3!#O^~!#O^X!#O:~!#O:2!#PrF!#O^yiQ5LQ4ZQ5MQ4LQ5NQ4>!#O^H!#OgQ!s%%!#OmC!s%'6wO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO2S7L!sr07JO2S7M!#~K0!#}f&7FO2O3S7N!sE:EO2!#P;+mQ5pO3S7O!#P>/S7P!u;&!s/=g01ZCS7Q!u[67KO1S7RO1S7SO2S7T!#Qp87RO2S7UO3S7V!sH:GO2S7WO3!t,'aO2S7X!tx'Z!$%D51@Q!#[N$S7YQ5oO3S7Z!v#:HO2S7[O3S7\!so:!#sH'NO1S7]!#Do%2Q6xO3!sS&7YQ5mO3S7^!v^-O2!xr3!uz+!ua+7[!s/'N!#Th,!tq+nO3S7_!#Tv;!s?-!#U$<6~f4!s1'|f>!#S8-f2Q!$&q0!sL%{f5!#Ss/=O2S7`!sa23!sZ1}f>!sT&>O2S7aO4f7Q6z!#TF_!#SMP1UQ1CO1S7bO2S7c!#SU<UQ1{O1!#SR,2NO2S7d!#Os~!#Os11UQ74!z^%e!#{_&7fQ!#M?F!#OcqeO3S7g!uo+S7h!ur[!#Of8AO!#V;HA!v/$S7iO2S7jQ!#V9~!#V94D!#U{6UO3S7kQ7j!#R}h!tO@N!y1$!$+t$UO2S7l!urL!t#A!$/D1UQ7b!{a'@Q!$'gJg01ZoS7m!x}fBO6S7n!#ZhGS!}T'OO2S7o!#TV$!$+&O!%#J>S7pO2S7q!w--!$1o[!$,aR!%#2=!s%8!#W]-!s$YS7rO2S7s!va$!xd'S7t!wm;CO6S7u!z=eC!vC<73O1S7v!to,wO2S7x!sS7U!sV$i!uF1yO2S7zO3S7{Q66Q7o!uK+|!u%D!#\Ya!}]%6O2S7}!#YC/7xO3S7~!#ZPI!|^hDO6S8!#^ZH~Q!vN$81!u&$W!{_a!ya%!ub-!tm9EO6S82!y^k!#4r$DO2S83Q!#`H'c!#_Tf!#`H$83!srg7d!#`HO!xv;!t}@F!z710O3S84!t?+!tl@~!sa$D!#9WLT!vxa5!t>0!sr+!umXY!wl$!u_I!{O&X!u_+!#cd8O!#crq!#cj$!#cb$!#cY$!#cP$!#cG$i375__x1!s;%7i38!s5$!sD%!t-%!#ce%!s8$6i394__p!sF%9i3:4__p5!s4$:i3;4__p6!s4$;!#Qb_!#d26>!#d23!#cJ%=!#ah%!$<F16f7O2S85!#cS64O2S86f?!#e%0BQ14f>!#e%2f8Q16Q7Bf@!tK17CQ11f:Q2U!#Mq$!tI$!t,%@O2f8!%@z%<f!$zq$6f9f@O2Q7p!sU%!u4$7rf9O2fH!s9%1!t7$wQ7yO2S87fA!#e%'>!s0&6Q16f<Q7w!sW%!t,$M!#dY+=!s@$S88!si$!#`@%!t9+Q88O2fN!t:,fC!#es$D!s7+B!#es$D!uF'fD!#es%!%\d&B!#ff$6fA!$[-&!s>%A!tH$fB!t'/fDO2fE!s6&!s{&8!t{,B!$:N$89!#fY%CfBO!#fY3D!t50!s8%7wO2!uW%89!#fuk!s+M!#gGk37!s+$!st%!#gS/!s+$!t-$3!t-$3;f!$2',!$cb'!x[%:!yF&;!%/a$8!$]Q&8:O2S8=!s^'!$d?'o!$3[+!%'E,S8>!yx'!$e'&2S8!%03&!$^E$!$Av%8@O2Q6eQ57Q6dQ8@Q2o!s|,!#iJL!t`+!#iP&5fef4fkfvfyp+01Dp!%>~&Op!%/G&V!#if5Np+02Op+02QO!#g|$!#ipg!zh$!#is$!$gs/!zJ%8;Q6i!#j-~!#j-~!#j-~!#j-w!wR%nQ1!{9$A!{q61pO2Q1qO2Q6l!w]$Q18Q!sP%28!s:'!su$!#jc?!#ja9@!#MHN|O1!s$?S8B!#4}'8B!#Jx27]O1S8C!sS,DO2S8E!#l%:g01[SS8F!v>&!t%'8E!ui$S8G!#lJ[!#lD$!#lP$!#lJK!#k~~!#k~2!%2;-op+01n!#94-S8H!#4[%I!%2>420!s[$!sV1J!#>\'Q2ZQ8J!#>E&1>!s3'S8K!$rV,8LQ3^!sA,M!%2A:21!t@$!t;1!$mg%8OO2Q14Q8O!t<&!t&'PQ3cQ!sL+Q!%2A:22!t/$!t&1R!s\&S!xz&S!$sE08TQ3hQ!sL+U!%2A723!t+$!t#1V!$D5$!$sc,8WQ3lQ!s?&S8X!%2>724!sw$!sr1!%9x$Q8Y!sr,Z!$s{%!sB&S8[eS8\Q8[!#qY~!#qYH!xF8Jp+02!%Kj/S8]!u1&^!xF&!$~0$O2S8_Q5MQ4ZQ5NQ4LQ5OQ4>!#rC9!v]$!#jp$!#jd+tQ10f!t1$`!$>SZ!#M'E?!#M'2!s[GU!#X8&8aO8S8b!scJ!#Z%,8BO2!s1'D!#aC$!#M?-!#LsAQ10Q3@Q1!y_+c!#5Y%16f1!#E:%d!#DT,128f0Q6gfrO2S8!#8c$!$%bi8EQ6i!#>R~!#>R~!#>R~!#>Rt8GeO!$Uf$!#=gn!%v}4AQ!%s^C8f!#=g+f!t&$LO1S8gO2S8h!$&S;!#=K+!se&8h!#=K%i!#=K~!#=K~!#=KD8IQ8LQ8MQ8PQ8QQ8TQ8UQ8WQ8XQ8ZQ!#8<~!#8<M!#7Ra!#7HD!#5zWf!#5z+g!#5zW!#5n%hQ!#5d2Q!#5[qh!#5[~!#5[~!#5[~!#5[xi!#5[U!%aN$0O2S8jQ1^Q8jf0p,1SO3S8k!#[0+2Q6rO2g01[mS8!&0,%f1O3S8mO2!%k5$\JS8n!s@/of!#E@,i3<2ivpB113<!#5V6jQ8kg01\gf1f0O!#]=$8!#BI$g01^PQ!t7&Q8og01_jO!#]b+2b!sC-!#Wl-!#TM'mQ8o!s3$!#6IB>p+01S!%`_%QO3!%`\2T!#Hh/!#6s&!%Qt,U!sL$!#D50p!#GP%!#Y~$p!%_\:Wp+01V!sa1q!t>0!tD'!$;v:!sh$!%Yp$Q!%\e-[!#L;+3jO!%[j&!%Y]%8r!#cO,!%\S$!s@%!#L1/3n!#FB$3n!ux2cp!%Yb'Q!%[z4!#G$&s!wO&s!#KD/Q!%[r$!sK%!%[o2^!#J~2Q!%[d$^!sT2!t7%_!s<$!s0$!sV,pQ!%[Q$!sC%S8teQ8tQ3W!%Wy&!#Or+41!vA,4!#ON%!%WO%!v<0!s;'!%JT06!v:%46!v:3!%WA&!%Z3;!v\$b!xb1!%[m%8v!vR&v!vR3Q!sI&!%Z,8d!s~$!sy1w!vj6Q!s<'!%Y|7e!sq$!sl1!%\R$Q8x!w$1Q!s?&S8yeQ8y!$BM~!$BM~!$BMj!#P+7Pp+02O!vm/!vQ&z!yQ%8z!yQ&Q!%D]4!%mX$S8{!sQ&{!sQ&!$CVE!$CYQ!s%%!$C_?7SO1S8|O1S8}!y+%~!$@e88}O2O3S90!$>@&L!$@027MO3S91!sF'XQ!$>I3S9!$?J&9!$?S3!sm,WO3S93!$?O,!s@'6x!sr04!sr'!s/'!$C^'!u:+!t|+!$C&2I!$D~$gO!$Bt1!$BV47U!%EW17YQ7L!s:+!uf,!$Bn&93Q!$B6&O!$B<5!up6!v~%|!$p;'!$BV'91Q!$Fc&!uj&5!sl'!s/J!$BY4!th0!$BeB!$o5'!$pF&6z!$pF'7af@!$o60!$p<76|f9!so-!$C1&7`f@!#XF%@O2!$C%/6}!%G11?O2!t93!$C'~!$$F$9!$Bp;8C!yS$7c!$<Xe:Q7nO!$>o~!u6$!%=l$!uB%EQ6NO3S96Q6G!$<F%!%D\c7u!tOB!$rb'WO1O2S97!$Ah~!$Ah5E!x;,7kQ9!$pW~!t>$MQ66Q7d!#^y&98!$19D6Q!$A|N!wN:!$7JO!$7/CD!td$!$?ZD7tQ!$64&!$6V8F!$s,F!tZA!$DH&7e!zs%!$5RK!$:VQ!wm@}!$6t1!#U4D8!${G'yO2S99O3S9:!vuJ!tZAs!tZN!tA&d!$3b+!$9%a{Q66Q9!$s?J98!t<a!$@E,83!$@E$9;!xmy!z~9G!$O|C!tk$9;Q7z!#ZY%!$@?g9!$|nBHO6!$@<i75!$@1+!$x_g!s}&d!%$d%6Q75!s}g!$Xx%!$@<~96!z-10O!|tJ;!s^$E!#7lL!tTE!}j+!wRa5Q78!%W;+!src!u\/!sr+!$AW\!$U-,!sS@DQ!$AWTO!$A[~!$A[%!s+$!st$38i3=5__x1!s;%=i3>!s5$!$A'$!sn$!$Ag0!s+$!%#A$!tL$3;i3?4__p!sv%?!#Oih!$Af';Q!$Af'@O2f9!$Af6?O2fA!$Af47!%VB$!$Ac-86fA!$AY0DQ14f@!#R>$9<!$A\-9Q!$A\$B!$A\1DQ11f;!$A\'!#a[%fHQ11f9!$AD38O2S9=fIO2O2fJO!$B50CO2f>!$B5&Q11Q26!%#?,?fCO2S9>!sz4!sI&9>f>O!#b@+7!$A,&2Rf@!s0&!$?~%!$B=/!&?N$6!$Ae%wO2S9?!$B=89?O2fR!t/'16fF!$B=$G!s7+D!$B=$G!uN'fG!$B=1D!$Af$6fG!$B=0G!$B=$D!s9-EfF!sq'4Q1!t4,!s0&!$BG,D!#|3$9@!s6$afEf!&T?/O2fF!sb$fGQ9@O!$B/~!$B/8!s+/!$B;w3!s\$3!%\i/p!$BG9!s+$?f0Q8<Q!$As$!#j['yO3S9AQ!#jQ'!s6$!$6p%9B!&FJ/!yc%9!$I7%!#[_'!$07%9C!w|&!#\^,Vp+02U!w^/S9D!sU&!&Xu$Q57Q9EQ9C!$BN+M!$BN;!$;^'!$BW-U!tR%9BQ9AQ2ZQ!t/&!%\6%!tk%!$Bf/wf|p+01Gp+01Hp!$Bc&Up+01Yp+02Ep+02Ip!%|V&Qp!$Cd'p+02TO!#r6$!$Bml1!%^5,!$6w%9F!{D&G!{D%Q2ZQ!$1=%Q9!%^0/O2!x9,mO3!wa%!x;+mO3Q9!}%$!$CX~!$CX~!$CX~!$CXx!x=-1!$;H$S9H!%WB$9I!x=,!#iY'Op+0!%:9$!#ej/Q9H!xV;2!xV42O3Q9IO2O2S9JeQ9Jei3@2S!wm$3@i3A3HivpB013A!s+$<!u$$!$,zV6Q2ng01a@S9K!#7^+!s;%b]S9LO2!$,3;!sx&p!sx,6sQ16f0Q!sr/f0Q9LO2Q6p!sm-!sU&m!%1o'!&z{&p!%Zw$!sv/Q2p!sw$S9M!tn,p!s{$S9N!s~'+01G!sY$q!sz%!%hQ31!$@7%9O!x'&P!x'6N!#4_$!x'5O!x'29MO2S9QQ11Q9NQ9PO2S9R!#v%%!t7%!#v%/OQ!#rf'!xv%>!ye,!#u~3!s=%Q!&SE4!&1}$S9!&1X%9!&1X&!sd'c!sK,!#v35!#l_%9T!vd%9T!#v36!sK%!#v32!$Bf$!#v34R!sT21!#{/'!wX%S!sV+!sn%!s@%!sP,T!s6+3WQ!#zo&!&RH4Vp+01!#9m1UQ!$G0-9U!v%&Q1>!s3,!#v`-!s;&!$G#2!#{Q%S9V!vr&V!vr3!sI'!#vk;Xp+01W!tl1!&Yy%9X!w2&X!#vk3!sI&!#vk8Y!s~$!sy1Y!wJ6Q!s<'!#vk7!w9$Y!sl1!#}]%9Z!w`-Q!s<'!sf2[!sk$O!{s410!#w3A2oQ!&OC%0!#vmA2lQ!&H@%0!#wcA2\Q!&LR%0!#wEA2}!sJ$e!s+$!#wK?4!#5c$!#t9$!#wQ@!#^|$HQ10f5!&={$9[!#Ks+0O2S9\Q14f0!&A;&9]f=!sO&^!sO,8!y|$f8!sL+_fE!&<~$9!zV,f@O2Q9<O2S9afM!sE&b!sE,H!sk%!$PJ$O2S9cfU!sL&d!sL,!&>:$f!&>9'9ef]!sL&f!sL,!y{$4f!&a#&S9g!#xy-f`!sE%`!sE+hfm!sk&i!sL,h!sL%!&tc&S9j!$/8;f1Q5WO1S9k!#yP4!w%$!s%8!#vV06y!#vM3d!#ut+hQ5nO!#vN15pQ7_!#uY'S9l!#tJ&!s//!#tS-!%f&Dyf8!#sV,!#tS1!s2+!sg2!%eI%5!#u4+8!%8,2v!#s\F!#ix:fQ!&4?F!%3tE!#^:?:Q6@!#[YL!#d%g;O6S9m!#`yJ!}c%EO2S9n!#a+%!#i^g!uj-!tu9<O6S9o!#iOjn!w$~!w$4=!#h'H!w'+!#iv$p!#h9rp!uj'7!#gye!$~-,7d!#dp0!s}&!#aNF!sf%@!%03,CO1S9qO2!&987!#`xp!#`6=!#6;J!#7L&7O!#9v$!#_8'!&7&$6a!#_g0!sA$86f7!$xi'!sg$6b!#]I,9=f=O!#]:+:O!#\v&!$?#$6Q16f:!#\v%r!#\v9r!#`o$O!#JE&9!sm%6f;!$vL37!#SD%s!#I$$f8f7O!#H]0!sN%9!%_'$!wa$!#[fP!#ZpS!#Z@<!#Z4'8>Q8?Q14fgQ2[O2fg!$t--9!#L]'!#W2%fafhfof6fm!$s_2VfuO!#W2$!#WJ$!#R,$!#R9-!#U,$!#RQ$!#Ru$!#SA$!#Se$!#T1$!#TU$!#Ty$Wi3B2r!zT$3Bi3C2q!s2%!#R]$!#Uu;i3D2r!{8$3Di3E2q!s2%!#Sw$!#V5;i3F2r4!sP$Fi3G2q!s2%!#UE$!#VM;i3H2r3!sP$Hi3I2q!s2%!sD%!#Ve;i3J2r!&-C$Ji3K2q!s2%!uB%!#V};i3L2r1!sP$Li3M2q!s2%!#YS$!#W=;i3N2r0!sP$Ni3O2q!s2%!#Y}$!#WU;i3P1r!sO$Pi3Q1q!s1$!#ZG$!#Wk:}Q9QeQ9QeO3i3R2HL!~^$R!'UC$!#S@0MO2Q8FQ9QQ9R!#HrM!#Qm$!#M7&!#Qm,V!#M{-!s7%2!#M}&!s5/!#Qw1!$kJ%!#Qw4!#M,&tO!#N'$t!sf&!#N''!sK,!#N,/3!&eB%3\!#Qj6!#F;$!#Qj2!#MF6!s>-!sT+3f!#LU$!#Q`0!#M$+8rQ!#L5y!$r{-jp+01iO!#N&3!#Rk4k!sU$!sP/S9!&~509!&~5-9u!wj5!s;'!&~/;!vG$!&8F/S9v!x&&w!x&&w!x&3Q!sI&!#S/;m!t%$!s|1!$Hr%9y!xO%9y!#S/4x!xM4!sy,n!s~$!sy1z!xg6Q!s<'!#S/-!$v|%Q8H!#Rk-!s<'10Q8KQ!#P|~!#P|FQ9[Q9]Q9^Q9_Q9`Q9aQ9bQ9cQ9dQ9eQ9fQ!#Np$9hQ9iQ!#N7=Q!#N0J!$FN9!&4U-!%^h'd!s:6g!s:+7_Q7ZO!$Dm-S9{!#N/&!s//!#N8D!#MO%2Q5u!#Ml;!&4x'vf6!%^s8!sO,w!$B\H!#GiP8!#GiB7e!$>o~!$>o5SQ6@Q!%\W,!#K\`kQ6@!$'EL!#K\Q<!#KDGNQ!%W:&!#O8h!uD-P!wWG!%RFD!umQ!#R2H!us,xO3S9|!#N3r|!u{'!#Qre9|!$/s1!zgH!uW%X!#Mz+7vO1S9}!$mZ'!sG%JQ6W!#N3z!#N#^<f6Q14f5!#<f&!$,F'4!#Mx%7!#Mx3!$+[$2O2f5!#N#':Q11Q85!$+J36O2f;!#N-,8O!#N-&>!#M;+8!#N-%~!#N-9~!%J_$O!#N-'!$'4$!&_9'Q9sQ9}O!&^S%!&,BU!#MZH!#MNK1Q12fg!#MN=S!#MG>!#wj$!#MGkpB213!sz$!#M;B!sJ$Dp!#M/E!sJ$Fp!#L{E!sJ$Hp!#LoE!sJ$!t4$!#LcB!sJ$Lp!#LWE!sJ$Np!#LKE!sJ$Pp!#LAGReQ9ReO3!#L;+n2001000010211000!s'$Q2nQ2z!%H~+1!&+UG>i3S3LS!#Oe$Si3T2H!#Qc$Ti3U2H!#Q9$Ui3V2H!#Nu$Vi3W1!v]%W!'aA+!'`g&O1g01d:!s9,!$qh=!$q2$!$ol,!$g{G!$g3yLf3!''@%J!''@$pB0124S:0Q5VfK!#kR$:1!$~c\a!#8/'8a!$}vF9\!%4r'!#39$f0p!$m4&bO!&^K$!}l%!$'&$!$'6$!|^%!}&%!yj%m!#3#$p!'L1$!{L%!$+pv}p!yL$p!tN+3!~L%!$,0?3W!y6~!y6w!x}$Q!xv^!#=t@!$I-$!%<1':2!yK+:2!yKG!$>:$0O2Q15!yR5cp!'Mp$!s\$!yRJ4!yR&\!yR~!yR[O4O!#?f$0!ux$~!%#`$n21!#5t$0012!s/&!sV%i3X4FKB!s4%Xi3Y4VSZ!&Hg$Yi3Z4INF!s4%Z!sp'0!sp60!sp$[3cf!s3%[!sS%i3\1x!sX113\!tJ-]2A!#65$]i3^2A!#9H$^i3_4VLOC!s4$_i3`3VAB!s~$`i3a3VIM!s3$a!t`Eb2RV!s2$b!sR+1!sR;c3UZ!$LN$c!sSEd3UZ!$Lu$d!w$+!sS<e5VLOC!s5%e!t&Ef3FK!$6X$f!sSEg3FKR!s3$g!sSEh3TOP!s3$h!sSEi3IN!w<%i!sSEj4FR!$O~%j!sTEk4AB4!$OD$k!sTEl3A!xm&l!sSEm3ALS!s3$m!sSEn3ALO!s3$n!sSEo3A!uX&o!sS?213W!sL$Ri3p2H!#@1$pi3q2H!sd%qi3r2H!z$%ri3s3len!s3$si3t1!we%to").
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
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in SW. lia.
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
      intros a H1 H2. afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      pose proof (div8_bounds a). pose proof (div8_bounds (ac_sp F)). pose proof (div8_bounds ATOP).
      assert (SPA : ac_sp F / 8 <= a / 8) by (apply Z.div_le_mono; lia).
      pose proof (div8_bounds (ac_fr F)).
      eapply warmGA_outside; [exact WA| left| right| | | | |]; rewrite ?shadow_of_div in *.
      - unfold SHB in *. lia.
      - lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold SHB. nums. lia.
      - unfold SHB. nums. lia.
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
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WA]. intros [l h] X0.
      (* Orig/ r3: either footprint's piece is one of the six, a piece of the locals and V, or of the locals' shadow *)
      assert (X : warm_baseA F S (l, h)
                  \/ (ac_fr F + A_FK_LOC <= l /\ h <= V_A F + A_V_SIZE)
                  \/ (shadow_of (ac_fr F) + A_FK_LSH_LO <= l /\ h <= shadow_of (ac_fr F) + A_FK_LSH_HI)).
      { revert X0. generalize loc. intros [|] X0; cbv beta iota delta [warm_bodyA] in X0; [exact X0| left; exact X0]. }
      clear X0. cbv beta iota delta [warm_baseA] in X. cbn in X |- *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      destruct X as [[X|[X|[X|[X|[X|X]]]]]|[X|X]].
      - left. left. lia.
      - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds (ac_lo F + 4096)).
        pose proof (div8_bounds (ac_sp F)). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
      - destruct VLOC as [(cf & INF & VSZ) | VST].
        + left. right. right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [exact (In_LBa_fk _ _ _ _ INF)|]. nums. lia.
        + left. left. unfold amem_rng, SHB, HIGHMEM_LO in RV. nums. lia.
      - left. right. left. destruct ACI_FILE as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - left. right. left. destruct ACI_BUF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
      - right. left. destruct (SI _ X) as (b & Hb & B1 & B2 & B3). exists (to_ablock b). split.
        + apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb.
        + destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
      - (* Orig/ r3: a piece of the locals and V: inside the fake frame's block, as V's piece is *)
        left. right. right. exists cf0, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0).
        split; [exact (In_LBa_fk _ _ _ _ INF0)|]. nums. lia.
      - (* Orig/ r1: the locals' shadow: the shadow of a range inside the fake frame's block *)
        right. right. right. right.
        exists cf0, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf0).
        split; [exact (In_LBa_fk _ _ _ _ INF0)|].
        pose proof (proj2 lsh_bounds) as LS2. rewrite !shadow_of_div in X.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. nums. lia.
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
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1; lia.
    Qed.

    Lemma glob_shz_frame_armA : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      (* zlib 1.4,         ABase.AIMG_HI ([a1115]) is no longer AddrA.img_hi ([a1115]); the bound the two uses
         below need is a + 1 <= ATOP, which either gives *)
      (*           r2 (          ): the 11-15 literal image top is the r2 symbol AddrA.img_hi (= ABase.AIMG_HI on r2) *)
      assert (Ha : 0 <= a < AddrA.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. afacts.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia).
      apply warmA_outside_shadow; [lia| lia| left; nums; lia].   (* Orig/ r1: an image byte lies below the fake frame *)
    Qed.

    Lemma rt_cells_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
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
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
          nums. lia.
        + nums. lia.
      - intros iv Hiv. pose proof (S_win iv Hiv) as SW. nums. lia.
      - rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). nums. lia.
    Qed.

    (** r6: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) ride through: ashenv's and the
        canary's cells are image cells clear of the FILE and its buffer; stdout's clean buffer and the strings' shadow
        lie in the image's shadow; the strings' bytes are image bytes; the windows' writability rides by wmono *)
    Lemma penvA_m_frame_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply warmA_disjoint_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard];
          apply warmA_disjoint_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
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
      intros LOC. pose proof WA as WA0. rewrite LOC in WA0.
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      afacts. pose proof stk_sh_bounds as (SB1 & SB2).
      unfold aclientA, winVA, alib_w, GLOBALS_TOP, A_DSLC_LO, A_DSLC_HI in *.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - eapply warmA_outside; [exact WA0| right; lia| right| exact H2| | |].
        + rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)). unfold SHB. nums. lia.
        + lia.
        + lia.
        + intros iv Hiv. pose proof (S_win iv Hiv) as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in SW. lia.
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (blkA_range _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3).
        eapply disjoint_outside; [eapply (warmA_disjoint_blk b a 1)| ]; try lia. apply in_or_app. left. exact Hb.
      - pose proof (FKA _ Hb) as FK. pose proof (div8_bounds ATOP).
        eapply warmA_outside; [exact WA0| left; unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FK; lia| | exact NV| | |].
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FK. unfold SHB, HIGHMEM_LO in *. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
        + unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK. lia.
        + intros iv Hiv. destruct (sfa_fk _ _ _ _ SF iv b Hiv Hb); lia.
      - (* r3: an image byte the heap interface keeps (aci) *)
        destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
        pose proof (div8_bounds (ac_lo F + 4096)).
        eapply warmA_outside; [exact WA0| left; nums; lia| left| | | | ]; rewrite ?shadow_of_div in *.
        + unfold SHB. nums. lia.
        + (* zlib 1.4,         V sits in a fake frame, at or above ABase.AIMG_HI (FKA at VLOC0's block); the 1.3.1
             text took it from AddrA.img_hi <= V_A F, which was the same number then *)
          destruct VLOC0 as (cfV & INFV & _). pose proof (FKA _ INFV) as FKV. cbn in FKV. nums. lia.
        + intros HH. apply NA. right. left. exact HH.
        + intros HH. apply NA. right. right. left. exact HH.
        + intros iv' Hiv'. pose proof (S_win iv' Hiv') as SW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in SW. nums. lia.
      - (* r3: the shadow of the stack at/above sp, or of a caller's fake frame *)
        destruct Ha' as [H1|(b & Hb & Hr)].
        + apply warmA_outside_shadow_hi; lia.
        + pose proof (FKA _ Hb) as FK.
          unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
          apply (warmA_outside_shadow0 LOC); lia.
    Qed.

    (** Orig/ r3: [presFA F (winArmA F)], over the locals and V, the contract's window (ArmStmtA.arm_postA): for
        EITHER footprint *)
    Lemma presF_armLA_core : presFA AI F (winArmA F) m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_minvA ()) [] "#0VHp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g009@S11g000NS12g000jS13f0O2g001HS14f0g00AWS15g00;jS16g00<HS17g00<mS18O1O1S19Q16Q17!s%4!sE&:O1S1;O1S1<O1S1=O1S1>O1S1?O2S1@O2O2S1Ag01eTp,2rcp,2AIp,1Fg01flS1Bp,1FO1f1O5g01hCg009[S1Cg01h^g01i@g01icS1DQ1;!tA%EO1S1Fp,2m'g01jAS1Gf2O1O1p,1mQ!s3'O3g01<1S1HQ1CQ!t>$kES1Ig01lBS1J!sS/3g01RJS1KQ!t'%LO3O1S1MQ!sc'Q1IQ1J!tA$Q1Gf3O1O3Q!sM%pB1000p,2MU!su&g00o6S1NQ10f2Q10g01mPS1Op,1Wf0O2i201zpB0120p,3AOKg007f!v<&1FO2Q11!tE$0g00:5S1Pg00:US1Q!vJ%!wW$!w/$RO2S1SQ13O3S1T!s]$!xN$dS1Ug002AS1V!s~$!s[&!x45>!vI$1S1WO1S1X!s2%YO1S1Z!yA$=RS1[!tE%O2S1\!t2%Q1UQ!s='g00>gO2Q!tl'O2S1]!sM'Q!sJ+@BS1^!sH,_!sH'!s:&Q15Q!z%$g00B4S1`Q!s%,!z',aO1S1bO1S1cO1S1dO1S1eO2S1fO2S1g!vV+Q!vQ$3fS1h!t,'!vI$i!vI&jQ!|&$BYS1kg00C0S1lQ1lg00CPQ10O2!s'$S1mg00D\!u:+F2S1n!u:&3S1o!w7+GG!ua+!t8$g00Gdg00I=S1p!sW&!um$q!tG%JQS1r!w_$g00KhQ!sK,S1s!v{$sg00MBO2O3S1t!s[%NaS1uQ1kQ1u!}r$P<S1v!t\,wQ!sy,QQS1xf1O1!sr$!s0$g00RkS1yf!tX&zO3!zx%i211bpB1121S1{!t9%TES1|!vf$0!uZ$kQ1ug00T_S1}g00V:S1~f0O1Q!v~'g00WUS20f0!|$%!tf+!yC%g00Y6S21g00ZMS22O2S23Q!sU&!s4$4i221c!{{$2S25O2S26!tI%g00[eS27Q10!t6$\ES28!|&%\eS29Q!s4$!u_$!{H2!yT+!s//7Q!yr0;O1S2:!{k%!s$=!t%1!sl+!zT%2!sj$<O1S2=O1S2!|a%2g00^BS2?!u-$O3O3g00^b!xY/2@O3S2A!w$&!uX&!uE&29Q!sa+Q!sO%B!wb%`9g006SS2C!z/&!vm%D!|_'!~E8!s%8!v+2!s;$!uC%EO1S2F!ut'S2GO!v=@S2HQ!t]'O2S2I!#3++!tt2J!~O+!v?$aPQ!|-02KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YQ!#6k%4O2f0Q1TQ2Y!ta$\Q2X!sB'8!sB%!s9%1Q1]Q2W!sB'<!sB%!s9%1Q1_Q2V!sB'@!sB%!s9%1Q1gQ2U!sB'D!sB%!s9%1Q1jQ2T!sB'H!sB%!s9%1Q1oQ2S!sB'L!sB%!s9%1Q1qQ2R!sB'P!sB%!s9%1Q1tQ2Q!sB'T!sB%!s9%1Q1{Q2P!sB'X!sB%!s9%1Q26Q2O!sB'\!sB$!s9&1Q2AQ2N!sB'`!sB%!s9%1Q2BQ2M!sB'd!sB%!s9%1Q2DQ2L!sB'h!sB%!s9%1Q2IQ2K!sB'l!sB%IQ2Kg00gGS2ZQ26!#8p-!#3P'O2S2[fA!|=$3LS2\!tu$[!yE$ga!#:k'!{OP!s%A`!s%:!sA>!s%5!~i&]O1S2^!|4;_!s1,`!sJ9!s$GS2aQ!#=m'O2S2bg00ho!v9/!#>3A!s%V!uq=2_O1S2c!u-E!s$AS2dO2S2efD!y0$|Q10Q25!yW't!{3%0Q24Q!#:/&Q1}Q1~!#;+$!#=}&20f1!#9x1S2fQ12Q!#9f$1!vP%g!s~'x!s~%!su-3!su23!su4h!su,4!su%ifQ!sd&5!sd25!sY%jf1O2!#=6&Q1xQ2jO1S2kQ1UQ2kQ1y!s7$O2O3S2lg00j=!#6@+1Ug00knS2mg00m@S2n!xN2;O1S2oO2S2pO!{}%WO1S2qO2S2rg00d<S2s!#C8-Q1ZO2S2tO1S2uO2S2v!uH$s!#CI+1S2wg00m]S2xO2S2y!#Ej$2vQ2y!vY'~!~2%!s9$2!#DF$!#Cz/p+01BO2Q14!s0$Q1fO2O2Q1H!uQ-!#>|+5;S2zO2S2{!s^32JO2O2O1O2!t5$|Q1m!s%$!xt%mf0Q!#Br,2|!t+%g01n[S2}f0!tW%C!sw+C!w:$!s?$g0203S2~!#?l$S30!t7$2pB012!t=-u!s%$1Q1w!u[-x!t$:!s?%Q1y!s{'1!ul1!uV%!s[/!uV'S3!tL51g021KS33g022g!#MV+O2S34!vG+H!wF'!#5k7!}d/!s8+!sA/!s2$2FO1S35!}\CO1O1S36!xJ4!#3m:!tH2!s>1!t=K7!va$!uZK!#4L1>!t+C8!uC4UQ38!#Cx52]O1S39!sb/:O2S3;!tmJ!s/2!sA$!#B8C3<!tm7<!t4$XO1S3=O2S3>!y{%!{`%24ES3?!s]7?!s]$:O1S3@O2S3A!{W%!|n+!#Ij-!uF,!~-&f0!st$f0!~$$S3B!sW&!|,2!|&'!#5H$4f1Q!{i%!{@,O2S3C!sR$!{{,!t',!{u,D!#O2$!|4&s!#Jy$O2O2i232a'!su$3!u6'!#4D%!|k&p+01@!}d-!#4A,!}f0!#4A$3!v['!sS4D!sS+D!#4n3!~$%!sH/!u1,E!t]-EO2S3Ff0!t,6F!sc+F!t,:G!sH+G!t,-Gg025ZS3Hp,3locp,1F!t<$,1Sp+01Hp,2WAg01[SS3I!sf&HQ2tO2!tP3HO2g0173S3J!#9I'1Q2bQ2eO2S3Kg018FS3LQ19Q1!s9$MQ14Q13Q19O2S3N!sw$3!sB$!s?'fO2!#Ph$S3O!s/'P!sN'!s\$Qg018nS3Rg019JS3S!t,%f1O3pB0000i242Ha!xP$4S3TQ3QQ3R!si'!z<$U!#Ym%B1!sI$Vg01:_S3W!#T60S3X!s\'!#WD+3Y!s:'!sH$Z!s4'SO2S3[!s~+!u-$\Q!ur&?O2S3]Q!ug,?!ug,@!ug,^!s/'_!u&&!uR&?!uR,!uL'`!uL1!}G$a!uL1bg019nS3c!#>0,2oO2S3d!s]'!#D6+!s8&!sF%e!s4'p!tj'!tg'fQ3WQ!#Xe03g!st'!#HR+3hQ!v8,iO2S3i!sn1jg01;PS3k!tj4l!#^t&0Q2o!#Yg$3mO1S3n!#Z;&!#@M+Ug0111S3oQ2o!t{$S3pQ1P!sz4qO2!#WV&S3rg01<JS3s!sM4t!wY&!s4%u!}%'3Q3qO2S3vQ14Q3q!sE$O2S3w!sx'xg01=1S3y!sx4zQ14!u=&2S3{!sx$!s7$3q!w9%3q!sB$!xq,|g01=XS3}!sr4~Q3m!v7'p!v7$!sZ&40g01>>S41!sZ342!sZ,3q!x]-!sa+3g01>dS44g01?@S45!si46eS47Q46Q3k!xg248!wq,1R!wq%49O1S4:!s<'!sV+UQ3oQ1RQ2n!sk3;O2!y9$!tb,<Q3s!sL3=!|<'!s4$>Q11Q3i!s:$i!s:$O2S4?!sg'@Q3y!sg3A!sS$!tt$2S4B!wP&1R!tJ$!xU$i!wP14CQ3}!sl3DQ49!uR&4;!wJ0EQ41!sT3F!sT,1i!|,,!sZ+GQ44Q45!s]3HeS4IQ4H!w8$!#4>/4JQ!vz,Q!vz7!sU1KO2Q1S!vz/L!vz$!sL1MQ!vo&[!v1$S!vo+N!s\'O!vo$!s\1PQ!vd0S!vd&S!vd2Q!vd$!sa1R!vd-K!vd0S!vd$!sT1T!vd-S!#70+!sZ+U!vd'!s]1VeS4WQ4Vf4g01@QS4Xg01@kS4Yg01AQS4Z!yf'O2Q4>eS4[O1S4\Q4Nf;Q!s3%]Q4?fBQ4XQ4YQ!sW%!~[%Q3ueS4^O1S4_Q3wf3Q3RQ3QfIf0f1O2i251!#9v$5S4!#7P$apB1!s5$afJ!sw019!sw%NeS4bO1S4cQ3^f6!sw&O!sw%!sr'd!sr$U!sr'efPQ!s[%fQ3Op-!#B\$0Q2?g01B2S4gO1Q27Q4gO1g01I@S4h!#mh$I^S4iQ10f!xW$jf1g01J<S4k!#ak$4g01JZS4l!#de%1K8S4mg01K\S4n!s;'LGS4og01LfS4pQ4pg01MFS4qg01MfS4rQ!sQ&Q4oQ!sG$Q!sB$NJS4s!sB;nS4t!tq%PcS4u!uG$8O2S4vg01P<S4wQ!s<&!#lF%2S4x!t~$QFS4yO7S4zg01QfS4{!t27f4O6O7Q1KQ4pO1Q4zO8g01U`!sR,qO2S4|g01VBf0f2Q!yO$W4S4}g01WTS4~O2Q1CQ!s6$X4f!vb$Q4~O3dg01X`!tk$3f1O3O4S50i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!x`$9i2:4__x!xn%:i2;4__p!sB%;S51!x`,11Q12!yB%!t]$12f1f2!#=T,129!s+$:!s+$;S52f0!#Cb%l!#AK$53!s3&!#I$&UO4i2<7__arith!tm$<i2=7__sat54!s7$=i2>!s7&3!s7$>i2?2z!sT%?i2@!sC&1!s7$@i2A!s7&0!s7$A!sN'B2H!sf%Bi2C2H9!s2$Ci2D3H15!s3$DQ1!#ES0bO2ei2E3H1!sT%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$H!st%i2I3H1!u;%Ii2J3H1!tO%Ji2K3H12!s3$Ki2L3H1!u4%Li2M3H1!u0%M!tp'N2H!tA%Ni2O2H!t@%Oi2P2H!t?%Pi2Q2H!u;%Qi2R2H!tD%R!s+$Bi2S2H!sz%Si2T!v=%4!sy%Ti2U!s7&!uZ%U!s+$!vT%@i2V!vk&!t{%V!s+$>!s+$=i2W1!ua%WO3Q!#I>-u!#7P$2w!#I8%Q1N!yX$U!#97/2oO2S54Q2mO2S55!sH$2f0p+01I!#4>%0g00oTS56!#7;+!#Lt&!#Bp$54O2S57!#Gd,Q14!#:W/57!#6O%O2Q!#Jb+3KQ3MQ3PQ3TQ3VQ3XQ3\Q3c!tk38Q3YQ!#F&'54!#F&159Q3]Q3_Q3`Q3bQ3dQ3fQ3gQ3j!#<G/!sr%:Q!#E6+!tn11P!sR3;!#<?,5<!#<?/!sG%=Q!#Dk-5;!un%5;!sE&>O2S5!#@;&5@!#<J/!sH%AQ!#DZ-!sg%2Q5;!#<J05B!#<J/!sa%C!#Cx+54!#<J-5D!#<J/!sT%E!sT-;!#<J45F!#<J2!s]%GeS5HQ5GQ3lQ3rQ3tQ3xQ3zQ3|Q3~Q40Q42Q43Q!#Df$48Q4<Q4=Q4@Q4AQ4CQ4DQ4EQ4FQ4GQ!#@x$4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4WQ4VQ4\Q4NQ4]Q4?Q!#<d$IQ4^O1S5IQ5?f4!#;x%P!#;x-Q4afQQ4bO1Q3^f7!sI&W!#<C/5JQ4efX!#<7$5K!#<7$!s%5!#6g&!s%428Q4gg01B^S5Lg01CJS5M!#:a$D3S5N!s1&\S5OQ!s%@g01E;S5PO1O1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO2S5[Q!tF'EZS5\!s1%FC!s-&d!#;u&5]Q!tc$Q5YO2S5^O3S5_!sa+GBS5`!s1&kS5a!u[$6Q2]!sb%b!sb'UO2S5cO3S5d!sb%Q!s]$Q!sH,RO2S5eO3S5f!sH:QO2S5gO3!sE1!tA$!y~%h!sP'OQ!v5$2S5iO3S5j!sR'!sG+PO2S5kO3S5lO3S5mO3!s$'g01HTS5nO2S5o!ws%Q!s/0?Q4g!#|Q$O3!#Ac&Q4hQ10!s+'iQ10f4O2S5pf2!s5&5O2S5qO4f!sR2!sX-8O2S5rf8Q!#B4'f8!sA&7O2S5sO4f3!s7&6O2S5tO4O4S5uQ!#BV%Q4m!#@Q6Q!#B88Q!#B38Q!#B-&OYS5vQ10!#Lq$5wQ!#B%'2:O2S5xO4Q4yO7Q!#Ao9:O6S5yO7S5z!#Au+!to:m!#Ce9RlS5{!u3TQ!u-%!y&%|g01SPS5}Q5w!u$&O6S5~!tb,!sp?!#Dj%!#vq%2S60Q5}g01TZS61!vF%U=S62!tD$|Q4vO3S63Q5xO3S64!t>'8!uwDr!u[\aO2S65!wc-;O2S66!tI&S6!wf<;O6S68O7S69!tmBg01ZoS6:!u1P!tC9<O6S6;!uOA!vw$!w@':O2S6<!uR'<O2S6=O3S6>Q4w!uy&!#ylI!#{K>S6?O2S6@!ww'7S6A!w[^!#{NS`!s%R7Q1YO1S6B!uI=!s$IS6CO2S6DQ4wQ6<!yK+E!x-;=O6S6FO7!#M%-m!vEU!xQ%!vK;!$$a$S6!#nl'S6HO2S6I!sX7!#rL-aO1S6JO1S6K!u[1LO2S6MO3S6N!u`$=!u`+O!u>C6!u`a!}\&!u6$P!tJ$!uq$6<Q6IO3S6Q!tX+R!tXD!}7g>O6S6S!wdG6QQ6MO3!|vT!s%+!$'+DS6TO2S6U!uz+VO7!},X!{#&!vk,W!uv;?O6S6X!{#j!#4D%]O2S6Y!vD9!}Y/S6ZO2S6[!vs%60!t|+\!tZf66!tO'!t3$]!t3&Y!t3+^!#9{v60Q4wQ4!#>J&S6_!w?;@O6S6`!w=/!v~FvQ6UO3S6a!t40O8!s$7Q4|Q!#U}%!#SO$!#Sa$8!#Xh$!#X`&X4__x3!s4$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x7!s4$\i2]4__x!t$%]!#YT$i2^4__p!#JC$^i2_4__p!t6%_i2`4__p!t6%`i2a4__p!t6%ai2b4__p!t6%bi2c4__p!t6%c!#JvP!#PO&f7O2f8O2S6bQ3mg01Y?S6c!#N`%6d!#N}$f4!#g-%2of2O2f9O2S6e!#O/&!#xc&af6O2S6ff;O2S6g!#}<$f=!t6$Uf6!s\%hQ6?O2O2S6i!s^&6C!s^%jf!#~h%2Q1UQ6HQ!#7-$kf:O2S6l!t1&!sk$m!s3$HQ1Uf9Q6H!sv%n!t?&C!sh&1Uf:!sC$S6o!sr$Q!#3F$pO2!tH+Q6oO2S6qfD!tI,f=Q6ZO2!tE%r!s:+1ZO2f>O2S6s!#^N%<!u_%tfH!sa+;!t2&uf<!#V-0!s+\!#_@0X!s+$Y!s+$Z!s+$[!s+$\!s+$]!#_d$!s+$^!s+$_!s+$`!s+$!#gJ$!$L|$c!#`,&25!#`,$6v!vT+!#mG+!v[%w!wO&x!sP&y!#Vx%6wO2S6z!s^'!$8g,n!#Z'$!#xM02H!#wi-6{Q2eQ5>Q5;!sX&!$7h,!#w%+!#ny'!#`$+25Q54f7fRf[fhfifsfvfzp+01gp+01kf^OJ!~$$<i2d!#]W%!#^\$d!#]Q$!s+$?!#]z$!#^-,!s8%!#^t$!#_d$Hi2e3H2!#^<$!#[N$UQ54!xP&|p+01jO2ei2f3H!#3J%fi2g3H2!t>%gi2h3H2!#_u$hi2i3H2!#a;$i!sy%i2j3H2!#a4$ji2k3H2!#4?$k!s+$E!s+$F!s+$G!t`%!s+$D!s+$I!s+$!ua%K!s+$L!s+$!#ap%!s+$N!s+$O!s+$P!s+$Q!s+$!#aR%!s+$T!s+$!#a0/!s+$!#`}/!s+$!v^%S!|G$|!#`8%S6}eQ6}!v<$55!s;&e!sO$WQ2wg015TS6~!#`Q,S70O6O3f0!#_xC!#_D:!#[[~!#[[C3Q3RQ4`Q4aQ!#pY,4dQ4eQ!#p5&!#6x5!#Uf%L!#W2&!#VU$SO2S71!s:'e!s/'g!s/'iQ5kO3S72!#V=%5nO2!#VP+S7!#VO9!#U{,3O2S74f4!#U{,2!s2-!s_15p!sO0!s2-O4S75!#V6uQ!#QA-1;O2S7!#QA'7!#QA;6O6O7S7!#S,C7!#C;l1`!$9Q$79O2S7:Q6[O3S7;!#@\07<!t>f76Q6]O3S7=Q4wQ7:!t'+>!#Bov4x!u9$v!t4+?!w;;7O6S7@O7S7A!tW+!#Yc:!#K%O8O6S7B!tuBvg01Y\S7C!#Or/38O2!s1':O2O3!u=+DO7O6!#CsP!#Ck$!#Cc$!#C'$!#B{$!#Bs$!#B/9!#A/&2O2S7Ef4O2S7F!s:&!}2$G!#>W%5Q6ZO2S7H!s=%I!s=+1ZO2f6O2S7J!#?=%5f4!#BA%7KQ11f;Q14f5Q!$Bi%!#Bz&!#>w]!#>_/f0Q12Q!$DW$lO2Q53Q2e!#<z7!#<q+1lfSfjp+01^p+01bfUO<!vo$<!#8},!#91$!#<W:!#9s$!#:E$D!$>W+!tV%bO!$>W&b!um&O1!#9K$!#;Z~!#;Z+S!s+$!#;`LW!#:j~!#:j~!#:jW!#9m,!#8cD!#7Lf!#6VD!#5sD!#4d[!#4IDQ!#4D2<O2S7L!s4'=O2O3S7M!#4J'N!#4J~!#4J+7FQ7GQ7IQ7JQ!#3O0>!#3O~<!#3O~!#3OM<!#3O3>!#3O~!#3Oj1l!x,%O2S7OQ1kQ7Of0p,1SO3S7Pg01\gf1f!sE$QQ!$R$,g01^PS7Rg01[mS7S!sl%f1O3S7TO2!sH%\JS7U!s@/Vg01_jS7WO!$Si'Q2xQ!sX&Q7V!#O'-!#S$&7TQ7VO2O2S7X!#5O~!#5O~!#5OJ!#Y>A!#IM2c!s/&!#IK-7!~]$YO3O3S7Z!#I:%!#J,7TO2S7[Q7Z!#Ia3!#y197!#I8+5qf7!#H~+S7\O4f7!#J56!sI%f4Q5s!sI%!sZ,]f2!st't!s@1^O4O4!#IvC!s=9!#w8\1RO2S7_Q!#w317`!#aKI<Q5}!#cu&2!vN$_!#IE+2E!{:$3S7aQ7:O3S7b!#af'!#d%w!#LX,6JO2S7c!#8`'d!#GB:9O6S7e!#hKE!t_9!#lqP5y!#f;F!#uL,!tE<8!soG!uv+!sq$6;!u\E7d!#O6lbO2S7fQ!#j|'!#t{&!#O$fc!#O$%g!u]$f!t$g7:!{l0S7h!zbx<!#R/1iQ6F!u0-!#ApP!#s>B4xQ7C!#o>,7j!#AO0!#AU]Z!s+$[!s+$\!#Ag5B012`!s+$!$Lv$b!#8?J49!#An'S7k!#j;%3!$RC'f7O2S7lf4!$<r+!#P2+5O2S7mf8!#<X$!#hz$:Q12f3!#j1%!#C&%2f3f6!#<]$f<!#dj%a!t$%n!#PE%9!#P\%of6!#hI'9!#r%$7pf:O2S7q!tk&9!$XH$7r!#Pl%9!sp%sfB!t?%DQ14f8!#P}$t!#DEN!#DWN!#hy4!#hsA!#D{$!#@U'VO3S7up+01o!#CX'oQ1f!#?w%uQ!#@e'!sP$v!vT&xQ7!$D}%7R!s1%2eQ4K!#Ek7!$Tj+Q7v!t-$f?fSfTfmp+01ap+01ep+01ifXO!#Dk$!#Ezc!uU+LO3!t-$!uR+e!uG,L!$m,$!#F6~!#F6ei2l2SW!s2$li2m3Hiv!|g$mi2n2!s2&n!$IA0h!$C:-7w!$IA$7x!sH$!$|5+f0g01a@S7yO2S7zp!#h0$!vE&I!sG'b]S7{O2S7|!vJ%!t>$0Q56!#n1+1S7}!#J:&oQ2oQ7wO2S7~!#nS,Q14!$aJ/7~!$Iu'S8!#h~\c!ub281Q3h!$J8+7w!$J8182!$cS/!sZ%3!$Ix,!tq11P!sR3!#4+,S85!$c5/!sG%6!$Ix/84O2S87Q14Q84!sH&8O2S89!sj':!$c8/!sH%;!$I{/84!|v%84!$I{08<!$c,/!sa%=!$IM+7w!$I{-8>!$c,/!sT%?!sT,8!wf,!sZ,@!$c,2!s]%AeS8BQ8A!#K1~!#K1DQ5IQ89!$It'Q!$IQ/8CQ4afR!$IQ$8D!$Iz'5JQ4eQ!$IbZ!#Ju,!$HA%Q!$Gg&!$En,c!$FV+!#KC$WO2S8E!s:1VO2S8F!sb4eO3S8G!s=4gO3S8HQ!$F\+S8I!#nw,S8J!to&!s/+!#Lo2OQ5ZO1S8KO2S8!sB+\!s+$]Q5[!u&,dQ!t&0!$GM9!$F&D!$D[ZQ!$CXJ!#KK%!$BzL!$AUC!#IL:!$?%<6E!trB>Q4wQ!$CK'!$4\F!$:gf!$9yr6FQ!$7x>6WQ6S!uRH!$5vC!$53[6_Q6X!#Gw\`!#GwG!#RO$a!$8o+6GO1S8M!#p/-8N!#H:6!#H@o!$4X%!s+$!#HF<B!$4$T6bQ!$3^'5Q!$3M,!$39$!$2v$6jQ12Q6hf7!#]O%6lQ6mQ!$2C'BQ!$1~&6qfC!sH%rQ!$1Q$6tfG!#GC$IQ14f<Q1UQ6uQ!v`$2!#GI`!#G[`!$1VQ!$1F&7w!$-2$8OQ3@O2S8Pp+025O2Q6vQ6yQ6zQ!$0]$88Q84!$0]T7w!$0]F!s+$!$0R4V!#E/,!$0R5!s+$e!#D@+!u2$1j!#D1'jQ1UQ8O!wc$S8Q!#GQ-!$o:$g!s+$!$l`$!$0F%!s+$j!s+$!$08~!$08e!%D=,7xQ7yO2S8R!#G&4!sC${O2S8S!uw%S8TeQ8T!$0W's!#G--8UQ6~!s70VO6O=i2o2H!#@%$oi2p2H!#Gl$p!#h=$n20010!s#$12!s/&!sF$Wf0O1!%ES2!%E@&Q!%E;+!%8Z-!%D{X!sh0!%Dh$3E!sm41Q33Q!%D-$CO!%D-0!%By$!%;&-!%At2!#yu$!sH0!%@O1!#mn$!sH0!%?F,Q!%?A$!sE0!%?->!%>%$!%=c-D!%=c/!uP$!%=]+!w+EE!tH+E!w+Z!sh0!%Hn7!sH/!%KF+!wM=D!wM8!x<0!wM8!sH0!wM8!sH0!wM5!sE0!wMQE!wM<Q!%@=$!wMA!%@J-!wM4!sbB!%@d-!sb1!%An,GO2S8Wf0!sm=!#3$-!sm'!sK$kQ1mf1!%O~,!sa,1!sa%J!sa+JQ!%Ov$1O1Q2~!%Uw$!so%!tX+KO2S8X!%U~%mf3!t#84!t#%M!t#+M!t#&4!t#%4!t#'g027:S8Y!uN$!so&g027XS8ZQ1mp,2LAp,3LBLO3S8[f5Q2Z!tH&5!tH0!s9&8[O!%$z$5!s9,Z!t'/!sH$O3g0285!%eE'p,3RNGg029Xp,1sO1p,1F!tJ-p,1mf6p,2HPf0O:!u^$!%We%2}f6!#TI$!s0&2~f6O1O2S8\!v0+16Q18!sB-Q12Q8\!#vj4!s}07!s}+7!sa%7!s}%]!s}77!s}+]!s}1!x$-QO2S8^f0!t3/9!t3+9!so%9!#p4$!t05:!t0'!sU%:!s<0!t@1!sa3;!sa1;!s<0!$Ik-!ty+U!%\x$!sl0=!sl1>!s<%>!sl3g02:b!sn'X!sg'!s3$g02<6f?!s?0Q!z:1!yD%g02=l!xn$!y2$!z<&_f?!z<,?!z<5?Q8_O3f;!z<$!#{n~!#{n~!#{n@Q51Q!%0y+2<!wR&c!wR%!xo&!s@%!s=%f^O!$L>$!#dkL!%3O$!#B9$J!#3V%Y!#EQ$2!$JJ&!#C;|o!s+$!tR%!$7}~!$7}~!$7}u!#NL+!#Yp%!$$-2jf1Q7!#~sF!$CrO5O6!$6LL4xQ60O3S8`!#RT'a!$aGS!$e<+!$w8$8bO3S8cQ4wQ!s~+!#S9S;!#R=01f3!%\&%U!%:u$S8d!#68$2!s9$!tM,Q1Uf2f3O2S8eO2!#PR?;!#6/$!},%!}9$O2!}K&!s;/f^O!$Vl$!}G^1U!}C$!vD/f!~h&Y!~h%Y!~h%!}c~!}cf!{04!$-~$!{$,!$-0?w!y%$!$+r&!y#;!vM$3!vH,f!sJ%<O7!#8p~!#8p~!#8pB!#3%6i!$97$2S8g!v|,!$Q4Vv!$Q4/!~yG8!$,L+!}kA!}P%!%EM$!%f[+Uf!~k-!#Hh$1129f0!|p%!$_r$!|Y\1Q12!|Y$!#:{%!#<E%2Q8f!|M~!|MiO6i2q2R!$nB$qi2r2R!#K}$r!#V?Bi2s2R!#Vk$s!sR?!#y^$t3Hb!uU%ti2u2Hr!s_$ui2v2H!#b,$v!t?C!#Md$!sL%i2w1x!sQ112w!#X'7!#S>@!#OY/!#S>7!sH/!#S>FEO!#S>6!#TN/!#S>7!sH0!#S>7!sH0!#S>4!sE0!#S>PF!#S><!vdH!#R[/!#[&%G!vC?F!vC8!wS0!vC8!sH0!vC8!sH0!vC5!sE0!vCQG!vC:Q!#U$$!vCDH!tI+H!z%:!sH/!z%8!t3E!#V>/!t38!sH/!t35!#N|,IO2S8hf0!t>@K!st+K!t>:!sH/!t>/!sK$kQ1uf1!&,a-8i!t50!#X&%L!sk+LQ1z!t57!sH/!&&=,!uE,M!&/=+f!&-{/8j!t@0!#XC%O!sv+OQ!&%:$4O1Q1y!&/F%8k!tS7!s[/!tS/!t,-5!t,%P!sP+P!t,&5!t,%5!t,%l!t,7!s[/!t,'Q!#Ub$!t,'7!t,%R!sP+R!t,&7!t,%7!#;H&!t&3S!sX+S!t&+fif9f5O!&1\-!#Vi&!s0'y!#Vi'56!#Tn,!%Sy'p!#Uq04!#nU-UQ3p!$0y'Q!%xH:Vp,2WAQ2Z!tm&V!%xC7V!%TZE!$QK~!$QK~!$QK+!#KD,!s%1!$QH47YO3S8m!$Q/77[Q8m!$P|J!%J}$!$P-&!%JV,S8n!%K0:!$P|%5Q5rO4S8o!s]1pf3!sw's!s@1q!$Q#]!$P-J7fQ5}Q!$O],S8r!#~VY7dQ5!$IYE!$%FQ8!#RBF60Q6<O3S8s!$N\/S8t!$&%=!%G9A!sr%!$N_0!uQB!$NZhx!$NO'!$MMig!$L?/!u;D!$MlZ6F!#L&Gs!#L&+!z`H!#X\2]O3S8u!xP+v!$+$~!$+$7!#40F!$M,'7Q!$M,'8O2S8wf5!$@#-xQ11Q6ff9!#CA&f;Q!#Y#$4f5O2S8y!%88&8zQ11f<Q12Q8y!$+?'12Q2a!t$%{Q12Q7Hf:!#8]%Uf:!$L{$8|!$M7$!t^$:!$Lx$8}!$+n$14!tp$f9f:O2S8~!t9$90Q14f8Q7pO2S91!$+>~!$+>>!#jK%xf_!#[,$!uO&6C!s:&O!$LC&!s5'S9!$LJ'!%gF'!$LJ/yf_O1!sU&!$+I'!t%$f?fSfUfxp+01lp+020p+024fWO!#QT$!#RlL!#Q6$!#Q`$!%l@%20Q2t!#RX&!$'#~B!#R^1!#RXLSO3!#>o~!#>o~!#>of!s%/!#>{2^!$B}0XO2S9!$Ba'eQ5k!$Ba/!$CY98KO1S94O2S95!sB&!$Cb'!$E35^!%eG2hQ8EO3S96!sZ'HQ5jO3S97!$E>&!#@OJ!$ix3rO4S98!#@d-<!%4b-!#@a2!#@['!s6&iQ10f;O2S99f9!s_03!s_1!sO$:O2S9:!$jv-f<!sG0<O2S9;!tQ1!#A=~!#A=%6=!$jE<cO2O3Q7c!$>w'!$j:[!$aCC!$k^&6J!#4~$<Q7CQ5|!#;x5!u|P!$HvJ!#D;$!u|/5|!tc,79!tc%=O3Q9<!v+e!wWA5!#A7/S9>!$Dc0!#E3h`!#E3G!%d9&1aO2S9?O3S9@!#E>09A!#E>=!%`g;AO6S9B!%Xfd!$nQ$D!#DZf!uh&!s+%UQ!xZ$!%_5%q!{m$!#DxN9>!#G5f!%[6$EO2S9C!$ni+!%b+'9D!t3f7fQ!%Z\&9C!t$+E!#HE`c!$nl09F!|6x<!#mT/S9G!#GtF9!zx,H!x6-!|L;!swE!y&,!ziF!t|-I!%\H:!#I>li2x4__x!sX%xi2y5__x1!#j9$yi2z!s5$!#l$$zi2{!s5$!#a5${!#Iy_!s%/!#J,'9!#J,+<!%@A$!$p1,f=Q14f!&,Y$O2!$OF+!s['2o!s[$=!$pf06mf@!#J\'B!#Iq%7f8O2Q6?O2S9JO!%ZI+f7O2S9K!$OS%12f7Q6C!#JO&Q1UQ6Tf?O2!~L$f7!#K#'=O2S9L!t&&?!%Zx$@!#K-'?!%B^$@!#K''?Q13!$6,&f>f!&0'$f;Q1Uf>f?O!#ji+4f<!t&%M!sP%<O2O!%[8h!#KNZx!s+$y!s+$z!s+${!#KfAU!#Jo'y!#KM&N!#`u-S9OQ!#K_$3vQ4KQ3qQ2p!#Kh,[!#KqD2wQ2u!#Kn&7fKfSfUfhfi!#Kv6!#JT$!#KvZ!w[$!#Ky%!&9;-20O2!#L0~!#L0e!u2+1V!&;G1V!u2$f2!%6f~!%6f~!%6fP!#408!#dA52O3S9P!$he$9Q!sH&9Q!%Xj,9RO3S9S!#Jf=7!%5T/f2Q7\!#JQ,7]f7Q!%5N$S9T!#cP~!#cP'!#=f%aQ76!#Ex,S9U!#E{}!%V]'9VQ7eO7S9W!#E~p!tSAP!#Bs05y!%ww_!so,68O7O7S9X!#CnCV!#Bafc!#c}4S9Y!t$g:!#Cc'!%8}+9Z!#Cc`6!#Cc1[!yvZ7?Q6;O7S9!$k6+!$j-QFQ!%ZG2!#Avo!$i2<!#3}F!#A/'6Q1UQ7lf3!#d+,9!'CK&2af4O2S9^f8O2S9_!$$T+2!%[1$9`!#c]$!#@T&!s:$af;!#c5$bQ6f!#?q%8!#@&$9O2S9c!s:+1ZO2S9d!s=%e!t`&8!#d8$9f!#@6%8f7O2fAO2S9g!%uX%4f8!%[xS!#?k`!$iM;f!%\P+!#d7$4!s0$Q9NO2S9hQ9OQ12Q9NQ7WO2S9i!#d73!#?M8!#e3+!#d0{!%]+/20!u2+0!%]+1!#?=~!#?=^!#>s~!#>s~!#>se!#>9,!#=UD!#<QD!#;]D!#9bf!#9&D!#8JD!#7uD!#7V_N!#7V~!#7V_9]Q9_Q!#6P$9cQ9eQ9fQ!#5f0>O2S9j!#5i~!#5iP<!#5i&!#5\$!#5Q~!#5Q[<!#5Q3>!#5Q~!#5Qj7OQ7Pg02?H!$fz4Sp,2SFf1f=f0f9O9Q2\Q!%^+%x!$bu/!s5%Q1y!s<&7T!#UU'2!%C$+2O3S9kQ1x!$cC&!sb'>!sb%!s<%!%Cs'!sU$lO!$6v,!sA+3O3S9mp+01Z!w7'1Z!t7,!sE$n!wD%!yX%9nQ1xf?!t/$!%nA~!%nA~!%nAV!~V0R!#s3E3Q5t!#OD,98!$3u-!&XH$!s\68!%^c$!#sf'q!s\1O!#r9~!#r9A2!%mm$9o!#r<0S9p!#IDY9>!$4qG!#dRE!%YBK!#k'D!#j@D!#i`D!#i3[7iQ68!%7S\;Q!%Ww~!$1[7!|:D!$1R08w!%WO-S9qQ11Q7m!#K2$r!%W/$4O2Q!%Vu$7o!#{I$sQ7qQ!%VM$7s!#dh$1fBQ!%V;~!%V;2!$0F5f!%V/0XO3S9tp+02?!#:Y'?!#7=%d!#7=$d!$G#$!#<aKdO1!#71+!t-$u!s|$!%U}%}p+021p+025p+029f\O!#;+$!%U}lNO3p!%7_%!uH%5!t_,N!%U}&S9v!%V$~!%V$2!#=6$!#=0Lp!zi$Sf0O1!#;o+?!wX%!#:f$9m!#:k~!#:k~!#:ke!#:nM!#:8-!sC15!$,g%!}~$wO4!$-[1!#;K,9!#:x&t!sJ1!#:xD!#9^^!#6T/!#9^V!$$R$!$g^+!#9^~!#9^~!#9^$!$H\B!%IM$9!%q-,!#:0X4zQ6F!#:0~!s+$x!#:6V!#:9-8!#y^+9O2!$Db-!$D_%!$AC%8yf2O2Q!$D'$!&TZ$ZO2!$76$x!sG$|!s3%yQ!$Cy$A!#Ol$!$Cp$!#^x'9O2fC!#:Y~!#:Y6x!#:_8!#:E%9!#ra%!#9k$!#:c&!#:FHy!#:}$!s`,Q9t!#:@<!#P3R!#:@0!#9`~!#9`o!$m6,211000!s'$i2|1!s{%|!sQ$m!s+$!%ht&!%hX1!%hI$W!#NU'WQ!%h:17}Q!%gJ\81Q82Q83Q85Q86Q8:Q8;Q8<Q8=Q8>Q8?Q8@Q!%cT~!%cTU8CQ4aQ!%c<D!~R?!s%2!'-%&ZCS9z!%a43!%aY'!s%794O1S9{O1S9|O1S9}O1S9~O1S:0O1S:1O1S:2O1S:3!$c%$!$Ey,:1O2S:4!s:10O2S:5!tL,8E!$EA&S:6!#z&,l!$Fl2:3O!sv$7!$FW3!sH$9}O2S:8!tQ29|O2S:9!s:&!$H1'8GQ8H!$Fc+!$Fe%O2S::!#{9%!s/+!t`+!$H2-9!%eS,:;!sY'!s/'9zQ!uA8!u13bQ!t~-!tj+7!%h&'f!ts9!tp<!w$&!u>$<!s:'!w-':5O3S:=!v[3:9O3S:>!uZ6!vH+5l!wh,?O!$K\:!w',!sj471Q5e!u;0!vP3!s/+!su,!u7'!u%+:8Q!tM%!w?+@!sd'@!%ht0!s$5!#C~=5r!&Yz2!#Cx/6!s6'iQ10f>O2f>!#CU0!$L919w!$L41=O2S:A!s\1!$L419;f:!tQ-7Q99!#XS~!#XS'!&-y$!$Kf87Q1b!$n4%66!$HeN!taa9?!ta69<O3Q7f!$J;~1!%3n&9!$D2&!tvB=!$M[~!$M[4!v603Q9=!$M@~!$M@'!&yk+:!&N&A6YQ!'#E'2dO2!v6L!$MrS!$kD>!$-HE!&5'+:CQ!$M>H!$0es9?!yzH!x\%9?!#bv&^O2S:DO3S:EQ!&>,H!v-F!tZJ!tA&!x~'!$PmdNQ4wQ:!$PmJ:B!t<a!'1#,9?!'1#$:F!tJJ!'0|gBO6S:G!x^G:FQ6MO3S:H!u&$U!xSg!ub,!tm:CO6S:I!xDd!$;t$!$4o+:J!w}a!$6h$6!$7j+!$;[':K!t$f6Y!$rW$:L!t'$!&oF':M!t'a!$7m1:N!suC!#VlQ!#3;G7_!$YO2!s^@!#XY$:H!~?,6!#9NY6_!t8G!$wX6!u}t!%}A'3@!$\V3S:OQ!%}B>!#Ze~012y!s+$!+YE${i2}5__x1!%Ci$}i2~!s5$!'3-$~!s+$!$V/f!s%%!$V56>O2S:P!$V8/!$<S0:Pf;O!&G`213f=O2Q14f=!$V]38!$V]+4O2S:Qf?O!&HH5:O2S:RQ12f:!#>v$!$Vr&CQ!$Va&9K!'1y%!$=V-!$z-,f@O2S:S!&Hx+Q!$=e$!sI&:S!$UW$!s4%6kfAO2S:T!tN&>!s=%!'3w$=!'3w%!tQ&!%T0%Q1Uf>!'0?$:U!'3t+!t9-Q:UO2fK!s:%!ut$D!$WR%!tp$C!#^}$D!u%+C!$X%$D!sU+C!$>t$:V!vw'!sJ$R!$XM&4f@!tV&C!tV&W!'1o$:XO!$?,-!#_`%BfA!s\%AQ1UfB!$Z5$!t}+!so%A!&$F$:Y!|%$!&K8$4fB!xY$Y!&&ny!s+G!$YRl}!s+$~!s+$!$Y^8!&&~$!#p9'h!#p9$h!$,@$!%;X-!y6%x!sA&4KQ4;!&'T%|O1Q1i!#aqC!&'c'!t,$!sq&p+02CQ7wf@fF!&'l%^fvfwp+01Bp+01Ep+01Ip+01i!#b9+p+02=f_f`O!%PV$!&+'L!#b@/!s+$jQ!&+'028O!#uV&8Q!&'x0!&'r~!&'rP!#c3R!v9%p!ua-R!#bN2!&'b':ZeQ:Z!uP%SQ8UQ!&'F$!s6$Wi302F!u0$30i312NVpB013!#c+$u!%RxG!%SFO!%SAE!%Nl,GO!%Nl6!%O[/!%Nl7!sH0!%Nl7!sH0!%Nl4!sE0!%NlPH!%Nl:!uR2H!uR8!%Nj/!uR8!sH0!uR8!sH0!uR5!sE0!uRQI!uR8Q!%Nk$!uR-I!uR8!%P1/!uR8!sH0!uR8!sH0!uR5!sE0!uR4!tp-J!tp8!&$X-!tp9!sH0!tp8!sH0!tp5!sE0!tp0Q8Xf0!tp,L!tp8!&%I-!tp9!sH0!tp8!sH0!tp5!sE0!tp11|Q7OQ7O!sV$!&xz$Q34O3S:[!si&!$,S'0O3S:\p!%QR1!$,V'!sE$]!t#%!y^$n!%S8,OO2S:^f1!t8&!t'+!sv%Q!sv+QQ!si'!t_,1!t_$!t\'Tp!%QJ1!&y@$!t:-SO2S:_!%TO$7Of3!se0!uC'4!&^o$U!so+U!u@,4!{s%g02@!+Uk,f5f1O4Q!$C>-5O3Q7R!sP$BL!sP-6f2!sP%13!t@,6O3O2Q56Q2tO!+#,02nQ2t!&Vs$:`O2S:a!%QN%4Q2tQ1UQ:a!%R:+!#sl%!%R@9Z!%R@1Z!sp$S:b!t\$!%RC,Z!$01?c!t_,!$\7$3!t`%!&\a':`!$tY0S:d!#u7~!#u733k!tp,e!&]o+!vM+1P!sF,f!$:@,:gQ3s!sA,h!&]]/:fO2S:iQ14Q:f!w8&S:j!sa'kQ3y!sa,l!&]T/:!&go%:f!&]T0:mQ3}!s[,n!&\x+:`!&]N-:oQ41!sN,p!sN-fQ2t!sN,q!&]B%!sQ+reS:sQ:r!#xBz:jQ5IQ3wfP!+#s$:tQ89f5Q!&\}$X!+#s2Y!+#s'8!sI&_!&]H/:uQ4ef`!&]H$:v!'%`G!#q%1!%>1'!&\['71Q!'Kh/S:w!#q%&!s/J!#qM4!'%e:!#q/25Q5q!#pn0!s?,pO!&%6\:BQ7@!#cDb<Q4wQ6P!#VI'x!#cG~!#cG1!#g4$39O2!#cO%y!#cOw!';dB!#c4%y!'m2'!#c1i!uD+7e!#bnc!#`g$!%8iK!#\n9!#lnm!#\|%6O2S:zQ!%|PR!sd&7O2S:{!w3+S:|!tq;5y!u3o7L!u$17NO7S:}!$wy%!#ah^;!utG!'z4+:~!x:-!%Ybo!'#rd1Q7G!%kV$2f3Q2HO2Q7!'iJ,7!#\Q0:Q!#Z0'8!#Zy$;0!#\Q8;0!$<0$!#;U$9df6!#F+/6!%YD$4f6!#Fj+f>!#FM-!sG->O2O2!%5I'!#\+,!$<w$7f!+P$$!%Y[w!'#DPm!$Mn$N!#HF0!s6%4!s0$!#HF%Q!#IN,!sE1!$vh%yQ6zQ2e!#Z&,!#Z@'!#EM'mO3!%Yw/Nfcfgp+01Mp+01Pp+01Tp+02Dfpfh!$PR&i32!'hZ%!z'$32!#Vt,!#Z%Mi333H!zh%33!u4&B!%Z@$i343H31!sA$4i353H3!{D$35i363H29!s3$6i373H28!s3$!sn&!t%$!&_S~!&_SV!#Z_W!vu&pQ:beQ:beO3!#HZ/!%6X/ZO!+Jy,:`!'$M$;1!s7$!sW$[f0!#An%0g0158S;2Q10Q2w!sI$2f0Q2x!sG'fHQ55Q70O6S;3Q12Q55!sD$S;4Q!s]&!$/W$2Q2r!s~,fJQ;1Q6~Q2tO1S;5O6S;6!sK%Q;1O2S;!&9M=:cQ!#Im'58Q!+Jn=!#Is$:eQ:gQ:hQ:kQ:lQ:mQ:nQ:oQ:pQ:qQ!#FD$!#J?j5:Q5<Q5=Q5@Q5AQ5BQ5CQ5DQ5EQ5FQ!+Hk$!#GXy5?!#GX$Q!#GQ$W!#G^$;8Q:j!$T~$:uQ4aQ:vQ3^f9!#GL%g!#GL/;9Q4efh!#GL$;:!&}]P!$;t2!$<V'^!#Gg2!%^P'71!&|c,!#Gk&;!$:K&!s/K!#GkI!$:-%q!%wa-7!$9,/!'m77!#G}%7!s624Q!+DE$!#H7[7e!#=lA!'GW$KO2S;!%\A0S;=!$5g~!#@[$=!%\D6xO3Q;!%\4e:BQ5!u?$!$X-C!#JY~!#JY3:D!#JQ$;!$1k&S;@!#JTp!%{`H;?!#JT4S;A!#JW_!uJ-BQ6;!#JZF!$'nD!#J0P!#HW<6F!sZ<}!'%2%!#Gf^XQ!#G9/!#GsF!#PY$xQ6U!{T-!$%0{!'#Rs1f7!#FK$!$#^1Q1Uf6!%<I$;C!$#i+3!+4x$!$#f-7m!#~`%f5!+B4$;D!$p]%2HQ6o!#Hq'?!#Hq+;!#Hq%E!#Hq9E!#}G$O2Q9y!#Hj/!#vV$f8!#Hj,C!#Hj/8O2Q9j!#~R$!#Hc3FQ14f9!#Is&4f:Q6u!%W7c!%/Sg!#I&$!s+$c!#I01w!#I0$XO2S;F!#I3/X!#Hl'X!#I3%S;G!#I6/!sH0!%B,$;H!#I9+:iQ:f!#I?,[!#IH<wO3S;IQ:`!ss$f7f`fkfqp+0!#iH$Zp!'hn%2NfzfrO!#Fm$<i38!#II%!#Gn$8!#EX,!#IIM!s\$3i393H!#HY$39!uM&K!#Ep%6TO2S;JO2ei3:3H!#I,%:i3;3H3!#Jm$;i3<3H35!s3$<i3=3H34!s3$=!sy%i3>3H!tk%3>!s+$!sE%!sX%!sk%!#J,~!#J,~!#J,A!w_%2p!#IM%\Q;JO2S;KeQ;Ke!s;,1!v~$?3SB!#MZ$?i3@3SB!si%@Q2uQ;5O6O3Q;3Q;4Q;6Q;7!#x+%25!&Az2]!zZ'1]!&Az+m!sR$4Q11Q2fQ2g!s[3a!s[+a!s[,0Q2hQ2ifyQ!,M>%2l!#J1l!#Ie~!#Ie2!#KEF!#jc~Q5?Q:tQ3wQ;8Q89!#J&9;9Q4eQ!#Ij<!#9e?!&&_<8F!%]J$;L!#IU'M!#I1&!s/O!#Ju7!#kC$!s}&N!sY'!s//!$]M:!#J?>tf3!$]G6!#It/8Q5r!+872!#JQ'8qf8!#kd%!$\P~!$\P19o!$\8P!#HJD!%^-t!%sJ';O!$|:$!#FN\!sr-P!#FNJ!#nE~!#nE3v!#Jj%Q!#j|I!#JgQF!#JgGQ!#n=q!uD,!'JpH!$PVD!#K'D!$OF[!z~n!#nL%!$ORO!#nA,;R!#Lh;X!#nAu!tuO!+0m'O7S;SQ6`!#N'a9B!tDG!#nk+;T!$QX~4v!$TW5:G!$QM>!'Ok~!'Ok8i3A4__p!t0$3Ai3B4__p!t8$3B!#<zV9qQ9r!#MV+2Hf2O2S;U!%}j$!#NM%!s:%V!$N{$Q;D!%,e%!#q=$5!#q=0A!#OJ+6!#OJ%W!#OJ9W!$L\$O!$NJ&<!$N[$=!s7-1!s7+CQ10f<!$O2$!#Ov-!&#b'!#Ov+G!#Ov/!sG,!#qb$H!#O}5JQ9M!ti+!tG%R!tG%fL!$N9x!%COa!#PH:pB113A!s+$B!%0:'aQ6x!vr%!#Pa&p+01A!#Pd$aO!#rn0!#H-'2a!#rn6!sE0!#rn-!xd&!'h,'0frO1O2S;X!$O#2;XQ6!%1aK!#Q5&!u$/!t4+fBfkfl!'SO$`p+01cp!'SY%2Sp+02Wp+02[p+01Df{O!#Md$<!#L\+!#Q=Z!s+$9!#K_+!un/1R!'7q$T!vF+T!wD$!$N}'3:!s+$;!s+$!t[%!#Q4%!s+$!#Q,~!#Q,~!#Q,c!#OL0eO2S;Y!#OO%e!#3V$!ys-1O2Q2!$Cg'!'XG&!sW-!#P$&ei3C3FK!tR$3Ci3D2_HpB013Di3E4INF!$PG$E!$OsApi3F3cf!sS%F!$Oz>213!yT$3@!#Ra0!|Q,1\!#Qx'\!#Z1'Zf?Q3!--r&!$GZ$!#R|-!#52$S;[!$G]2!sK0!sr&\!$G`2!sK0>!sK%]!~S/!sH1!#\6%^O2S;_O2S;`Q2ZQ;\Q;_f0O3O3O1i3G2H!vg%GQ1HQ;Z!{D'!us><!us4!tZ&a!us%;[Q;`!s/$\Q;_!tB$]Q;^!tB&3!%9:$!t>&a!t>?7OQ7PQ7QQ!+Ap>!#U\~!#U\~!#U\~!#U\v!#?iD!s%%!#Ti1!%4$-!#Ti/b!#T`&!s/~!s/[!%4g@!s$/!%Qs>!#VX$rf5!#VX,:!#Vd55s!s=/!&sb99wf6!sb-3!sz1!#WT5:Q9:!#WT2!#WB~!#WB$cQ!+Ds><!%4l&Y!#yEd7!+A<H!#SQ:!#N>O;O!+=p$!sE;P!#Rx&!&W`F!v_@9?Q!$G+-!#V>q!&XTG!wu&<O2S;cQ5x!#VI%!%/@g;!&7=&Q!&X]fNQ4wQ5!&uEK7!#[-k;c!#[-%d!wnx!%-SH;d!#[-r!uD+!%-5f;Q!&<u-!wcD!&\0aY!%+M/!#\&p!#Zg<!%1p9DO6!sr<S!s[;EO6!#Y|&S;e!#5,Y!t&:FO6S;f!#ZBF!%9q'!#Z?\z!tT;GO6S;g!%+LB!%+F{!$&NHB013A!s+$Bi3H5__p!&\0$3Hi3I!s5$!#F=$Ii3J!s5$2!s5$J!#Ape!'#16:O2!+M527m!#Zr&!#J=$;U!#YO$1Q;Vf!$KM'Q;D!#Zg%!&[p&;f<O2!%'X3;!%aG$O!%'P&=O2Q:RQ!#[\$:U!#[U'H!#S#&Uf?!#[U%h!#[U9hO2fIO!#[U+>!#[U$?!s7-1!s7+!ug$>!#[U4!%/''!#[U+N!#[U/!sG,!uj%OO!#[U4QQ14!&\w&!s`%!s4%fS!%&f~!%&f$!%&T`!#[kS!s+$H!s+$I!s+$J!#[}'[!$+&+nO3S;!-%Z%!$,m'z!#Z,$[O!#\/0[!#OH&2[!#\/6!sE0!#\/?p+01U!%+036{!tS0!th$jQ!tk';i!#\\3i!#\\-!s|+!+0t4!#\oA!ue+Q;j!#\f%tp+01Op!$QF&Zp+01]p!+Q~%2Mp+02Qp+02Uf}fuO!#Xn$!#\mu!v&+a!$TP,!w$$N!u4,a!+R?/!#\s~!#\s~!#\s~!#\s-9lp+01_!vg'1_Q9k!v]%S;keQ;k!u\%li3K4Hiv'pB013Ki3L3!s3'!u;$!#WD'!%jK=!{v+1[!%jK2!#Wz-!$-L~!$-L~!$-L~!$-L~!$-LL!s%2!#Ud$!%dy7!#Wn/l!#V6&!s/4!%lD4:4!%h%':!#Xf&!%j2%~O2!%kF,F!#V^'!%i$5!%e\'>!si1{O2!#Yb&EQ!'2N3O2S;m!tq'!s/J!$/pU!#WT%:f6Q9;!%e+,99f=!$S>15p!'LvA7Q:AO4!s^/f=!#YM-9w!%ei~!%ei77a!%eQ~!%eQ3:D!&@a<FO2!%eYi6XQ!$Ut~!$Ut%!uB0!$UiR!#OzU!%gb$:!'/Tg!sr%!$YC'!ugI!,w<%!$3z+nO8!$XL^!,`/0!sd9!$4]D!$7Gs!w$,!#W[E:DQ;c!#\@n!tL,!#\@k;!#W[J!$8HD!$[Qr:GQ!$Zq>;B!#ZYI!%a;D!$7'~!$7'+!#X7[;fQ!$2c]:OQ!#W/DO!#W7~B!%\W+!s+$}!s+$!#WIS!#@ve!#Vt6=O2S;o!#Vw/!sM+:Q1UQ;of9!#W</f?Q14f<!%\a3<Q1UQ:Qf>!sT/2Q13f<!%<Q,f6!$Yr0Q!'4\$!'3v$f8!$~1$!$4J-!#VJ+?f@!#W|5?O2fF!s9$:TQ!'4>$!$4S$B!$4S0KQ12Q:X!%\'4W!$2P$O2Q:V!t8&B!#Wm$!'5['fB!#Wm$!s7$!uc$B!#Wm4!%[<'!#Wm+R!#Wm/!sG,!#Wm$!%RU$!#Wm0UQ14!%[z&!s`&!#Z$$B!u/$!%[u$CO2fWO!%[e~!%[e9!s+%!%[kr!$5<\XQ8QO2Q;FQ;GQ!$]z'!#W<7R!#W<32eQ87!%\=-!sM&!#Ve,!%\IC;I!tU%7wfBfHf7f`fa!$^a&Lp!%%1&!$^k1>p+02Jp+02Np+02RfzfrOXpB!#Vix!%\I$!'yY'2K!%\I0!#VU~!#VU~!#VU~!#VU-!+ds$7y!-r|$!$/1-!s@&{!}|%O1S;peQ;p!+ei-R!sZ3!%^%&!$//0!%^$0!%b7$Wi3M3HI!$3e$Mi3N3HI!$_f$NpB012u!s+$m!%]hGn!$4l<i3O2N!#9X$Oi3P2Hi!s2$P!sX+1!s~9!&WM$!%Yy?J!%Yy8!s[AK!s[6!%Vm$!sX;M!sX0Q!-yz7!~Y$4f1!,vf$;qO!-yz@!sn$4f2!-yz5!sO$!$:V+!t$,!+#S'!tg+NQ2s!/2u$O2Q:^f0!tg6!v/$4f3!-wn'!td>4!sR%4!tdF!sQ+!td5QQ2sf4!td&!s]2!&^~$f5!s]6RQ2s!/3]$Q!%W&$!s]-7!s]%7!s]6UQ2sf8!s]$!#_6$2s!+%K$0Q1A!/21&1O!+>k$!%vn$5!ul'3!sS&!t+$!s_+!$s#$!vh5!'/f$f:!vhG!$J=+!vh2!t`&Q2s!+Yk$f6!t53!'K}+!t5$g02D0f<!+Wk~!+Wk~!+WkLf`!uh$f`!v%,T!+WWS!&|81!vu-V!'Jf~!'Jf4!+WV~!+WV~!+WVy!+KM2!+KC-!#NiO!#~L93!+WCGg02EkS;rQ1!,WM'9O2S;sQ1DQ1dO1!,''+;t!#Ov,;t!#NwG!+VY'1f1Q3BO2Q;q!#FQ3!+Ur%!zV+`O2f`fTO!#@w$!'x?\fV!|M$!{J~!{JeO!&-}$p!#=q'!#6=:<!#5Z$<!#6=5!s\>!#}[+!s\0!#6q,=O1!+?#$!sf8!&t]$f?!sf+Q11Q!+@Y%!+@V&!&'6,!+@P%!t'+A!t'&!+?q%!+?n&!#O9$4fCQ!+?U$fvf5!/G\1f5O1Q8lO3g02FNfE!+;K~!+;K~!+;Ko;L!#oz%u!#mZ&u!'y\I5p!-^X1!+;&/8!+;Q,s!$F9-!#lkF!'U#[9V!+9\u!#d~E!&L<'!$uD?:C!$toI!'Szb!tb%Y!#dAI!'B2~!'B2+!wx;I!,_#0!#k7$!#`\}!&=WZ!$k3-9`!$75&9a!$jw%!%;9&f6O2Q9xQ!&qJ&!,\?$8!#\s,3f9!%9l]!$hJg!#D8$iQ!&6o$ZO1Q1yfZ!$fq$!,[`%;v!$1C3v!$fyM!/f6'!t-%fi!&qX$p!&6M&Hp+028p+02<p+02@fU!,[yS!+kk43f_!+v,~!+v,~!+v,~!+v,~!+v,'!#9iJ!'hZ'!$%['7[Q9PO!+4OI74f2Q!+Mc58o!&gd/8Q!+M6H!+L=[!#6~@!,tw$!&LP';w!+Ljx!+,o?!%lzA!',7%!-Z`'!#:4E;w!#9@d!tb@8u!$PNP!+KR]!+%P/!tcAc!vG1!#::~!#::Z!+JH$7E!+JH&!+J,0!+hm&9^Q9sQ12Q;!&NS$8}Q9!'{+%f8!+wW,!#:=X!#:7k2!#9&'!#9n$!+II$Z!#9}&!&Iy$Z!#lh&!#:%8S!#:o%!#:}'!#::&!#:#2!#9z1!#8y$!#9z^Uf_!,$[-!#<1+!#:6~!#:6~!#:6~!#:6~!+}1&!#9v+!,1=8!#L:&!%fR0!,1OF!%43m8`Q!&$SR!$6S%<Q6M!$6S+!%75-!#9E98aQ9GO!,1HTY!#3{01Q12Q8d!+~w/3Q6LO!#{Q12\Q14f1Q8e!}u$f4f!+pP%!#3=>f0!0+#,z!%+a+ifa!,1Ba!t]%_Q2{!#3T%!t5&f_O!,#e~!,#eg!#wc$!#qn$!#s<$!&Q~m!'8O8!sF$4p+01V!/D%$UO!-oq$Wi3Q2N!t-$3Q!,%5C3R3H!/k8$3R!sS'1!u%?3!#te6!u%511!u%:!uI'!sFv!&HW,B!yH$013@!s+$?!uQ?!#xX$S4FKB!#xY$Si3T4VSZ!$bH$Ti3U4INF!s4%U!vpEV3cf!sS%V!%-Q@2Wi3W2A!{5$3Wi3X2A!$R>$Xi3Y4VL!&&^$3Yi3Z3VAB!sy$Zi3[3VIM!s3$[!t[E\2R!%0,$\!#yeBi3]3UZ!$d}$]!sSE^3UZ!$eC$^!v{+!sS<_5VLOC!v3%_!t&E`3FK!#{w$`!sSEa3FKR!sS$a!sSEb3TOP!sS$b!sSEc3IN!w<%c!sSEd4FR3!v/%d!sTEe4AB4!}f$3e!sTEf3A!xm&f!sSEg3ALS!sS$g!sSEh3ALO!sS$h!sSEi3A!uX&i!sS?212Wg02HFQ1DQ1>O1S;x!0Me&2g02I0f2!#@E-f1!&I/&Q!#p7n;n!#=BF!#or$;sQ;x!#=B,S;y!#^5+y!#=#BQ1!#|Y$!#|B%!$%A,@!#<?2f0f6f5O!$3>$<i3j6__sat!$,L$ji3k!s6%!#46$k!s<%O2O6O2Q1Mp,2WM!0Ps%f0O2i3l1X!wV$lO4i3m2HC!s4$!'J&$!#~%%g02J=p,!0Sf-Q!0Sa&p,1mp,2m'O6eo").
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
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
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
  Lemma penvA_rng_mono : forall RNG RNG', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG'.
  Proof.
    intros RNG RNG' LE (RB & STRS). split.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rrng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RB].
    - eapply Forall_impl; [| exact STRS]. intros p H.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact H].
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
    actx_siteA F -> presFA AI F (fun _ => False) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    vhull_okA RNG m (V_A F) -> vhull_okA RNG' m' (V_A F).
  Proof.
    intros F RNG RNG' m m' AOK PF LE (VHW & VHR).
    split; [| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact VHR]].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ).
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).   (* Orig/: 2048, fk_fsize_2048 *)
    assert (FR0 : 0 <= ac_fr F).
    { pose proof (FKA _ INF) as FK. clear - FK.
      unfold ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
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
      - right. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)).
        split; [exact INF|].
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]. lia.
      - split; [cbv beta; intros []| symmetry; exact EX]. }
    destruct (PF _ R64 CL) as [_ WV]. apply WV. apply WH. exact Hi.
  Qed.
End AMinvA.
