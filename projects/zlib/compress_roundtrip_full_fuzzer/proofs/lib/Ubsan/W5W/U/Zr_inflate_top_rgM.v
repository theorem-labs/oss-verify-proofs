(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [14] (pc-inflate           , zlib 1.4 on rt14): W5N's 1.4 edit of this file (        ) replayed: inf_loop_fi's
   conclusion is a match at 1.4 (FIR on a return, FI on a leave); the state size 7176 and the static range were
   already 1.4 here. The U updatewindow save area and the leave call's callee-saved registers take the 1.4 allocation
   of W5W Z_infl_leave2's ILVM (top_ask_rebase, top_ask_block_evt; Zr_updwin's ILVMz). Edits marked [14]. *)
(* W5W (pc-inflate           , the UBSan bridge,                s1): the U twin of                            md5                                   git merge-file         of base = u_port(                          md5                                 ), ours = my                           (its [U] hand edits), theirs = u_port(this file) (                   ); conflicts by hand, marked [U-RG]. *)
(* W5N (                  , the iinit re-point,           s3): twin of unit-d's                            md5                                 ; 3-way merged with                           (N4 + N6 + W6), 25 conflicts by hand, and N4's / N6's own lemmas restated in region form; module paths of W5N's files and twins moved W5R / W6 -> W5N (                     ). Edits marked [RG]. *)
(* [RG] merged by git merge-file         (                       ): base = unit-d's r6 W5R/P/Zr_inflate_top_fl.v md5                                 , ours = W5N/P/Zr_inflate_top_fl.v (N4 + N6 + W6), theirs = this file; 25 conflicts resolved by hand, marked [RG]. Our top's header: *)
(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                           md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* [W6 into W5N]                     g-residue's w6-r1 hunks for this file applied by                     (flush 0..6). *)
(* unit-d            (W6 restate,          ): copy of                            md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (7 refs); flush bound 0..4 -> 0..6 (1). *)
(* unit-d            (the next_in = NULL case,          ): INC also admits next_in = 0 with no input (P = 0); the
   prologue then walks the NULL branch (Zg_infl_pro0.inflate_prologueG0); the input's block is used only when P <> 0
   (imem_heap_pres0 below: the heap frame at an empty input). Needs ix_ok's weakened xo_ni (W5R/P/Z_infl_defs.v). *)
(* unit-d            (          s1, the inflate totals lift): Zr_inflate_top_rg.v md5                                  with the two total bounds dropped (RTI / RTO keep only the 64-bit ranges), final_leave_factsM (Z_inflate_glueM), and top_cfacts's totals mod 2^64, by                       with                        NEW file. *)
(* unit-d            (M0 inflate / the streaming bridge): W5R's inflate top in REGION form, generated from W5R/P/Zr_inflate_top_fl.v md5                                  by                         the input bytes inp at next_in P inside a known block, the output room's present bytes old at Q inside a known block (Zr_infl_rg). NEW file. *)
(* unit-d            W5 §1 / N2: the top level of inflate on a harness stream at any flush 0..4, generated from W5R/P/Zg_inflate_top.v md5                                  by                           a section variable fl in the context, the model and the API (Zr_infl_fl) where the source has 0 / Z_NO_FLUSH *)
(* W5R (unit-d           , W5 §1): copy of                        md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; in W5R, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (                    ). *)
(* w5-carry r2 (unit-d): P/Zg_inflate_top.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 76af4ddf4949fd1cedaa436a780f60bf *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Input Contracts.Stream.Private.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Framework.Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_fwrite.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_pro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zg_infl_pro0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_updwin_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_top_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Z_inflate_glueM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_inflate_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
(* W5R edit (unit-d           ): the harness-stream pieces (rt_zalloc's call site, the window grant's statement) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_updwin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_fl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zn_head0_pure.   (* [N4]
  the header window 0 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_ret_mode.   (* [N6] SRet
  never at a gzip header *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.HarnessSmall
  ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateSafeTY. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.RefInflateEqS. From
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA
  ubsan_halts.Z.RefUpdWin1 ubsan_halts.Z.RefInflateRel. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
    Require Import ubsan_halts.ZG.RefInflateEqB
  ubsan_halts.ZG.InflateFrameIn. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.Z.ZApiInst. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
    ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_inflate_glue.   (* [U] the N4
  updw_core_facts (image-free; the W5W alias is W5R's wbits = 15 one) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* [N4] the statement's block list is W5N's iblk_list at the stream's window size (Zr_infl_fl), as is zr_i_def's *)
Lemma iblocks_inv : forall (w w' : option bptr) Aw Aw' Wn Wn' (sp_ sp' : bptr) As As',
  iblk_list w Aw Wn sp_ As = iblk_list w' Aw' Wn' sp' As' -> w' = w /\ sp' = sp_ /\ As' = As /\ (w <> None -> Aw' = Aw).
Proof.
  intros w w' Aw Aw' Wn Wn' sp_ sp' As As'. unfold iblk_list.
  destruct w as [wp|]; destruct w' as [wp'|]; cbn [app]; intros E; try discriminate E.
  - injection E as E1 E2 E3 E4 E5. subst. repeat split; intros; reflexivity.
  - injection E as E1 E2. subst. repeat split; try reflexivity. intros NE. exfalso. apply NE. reflexivity.
Qed.

(* [N4] without a window the block list does not name a window size *)
Lemma iblk_size_irrel : forall (w0 : option bptr) A n n' (sp0 : bptr) As0, (w0 <> None -> n = n') ->
  iblk_list w0 A n sp0 As0 = iblk_list w0 A n' sp0 As0.
Proof. intros [wp|] A n n' sp0 As0 H; [rewrite (H ltac:(discriminate)); reflexivity| reflexivity]. Qed.

(* [N4] the abstract stream's wbits is its inflate state's (IREL's IEQ) *)
Lemma IREL_wbits : forall s_a x, IREL s_a x -> is_wbits (iz_s x) = is_wbits s_a.
Proof.
  intros s_a x H. unfold IREL,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL in H. destruct H as (HE
    & _).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in HE. cbv zeta in
    HE.
  destruct HE as ((_ & _ & _ & _ & _ & _ & _ & _ & E & _) & _). exact E.
Qed.

Lemma u8arr_nilR : forall m A, 0 <= A <= 2^64 -> u8arr psegs m A [].
Proof.
  intros m A H. split.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** the room's bytes after the call, from the walk's iout (Zg_inflate_mem.uncompr_joinG at offset 0, no prefix or
    suffix) *)
Lemma room_joinR : forall m Q (old : list Z) aout c put,
  0 <= put <= aout -> Prelim.zlength old = aout -> put <= arr_len (ic_outbuf c) ->
  u8arr psegs m Q (iout_bytes (to_bytes old) c put) ->
  u8arr psegs m Q (to_bytes (zstore old 0 (arr_slice (ic_outbuf c) 0 put))).
Proof.
  intros m Q old aout c put Hput Hlen Hob H.
  assert (LO : length (to_bytes old) = Z.to_nat aout) by (unfold to_bytes; rewrite length_map; unfold Prelim.zlength in Hlen; lia).
  pose proof H as ((HQ0 & HQ1 & _) & _).
  rewrite iout_bytes_length in HQ1 by (rewrite LO; lia). rewrite LO in HQ1.
  apply (uncompr_joinG m Q old 0 aout c put); [lia| lia| unfold Prelim.zlength, ZIface.zlength in *; lia| exact Hob| | |].
  - change (Z.to_nat 0) with 0%nat. cbn [firstn]. apply u8arr_nilR. lia.
  - rewrite Z.add_0_r. change (Z.to_nat 0) with 0%nat. cbn [skipn]. rewrite firstn_all2 by (rewrite LO; lia). exact H.
  - rewrite skipn_all2 by (rewrite LO; lia). apply u8arr_nilR. lia.
Qed.

(** Z_inflate_mem.imem_heap_pres at an EMPTY input (next_in = NULL): the input's byte range is empty, so no input
    block is needed (the next_in = NULL case) *)
Lemma imem_heap_pres0 : forall (X : ictx) s c r put LBx SPx m1 m2 (bs bu : block),
  rheap_pres LBx SPx m1 m2 ->
  SPx <= bv_unsigned (ix_sp X) + -256 ->   (* [U] the U inflate frame *) bv_unsigned (ix_sp X) <= il_S (ix_L X) -> il_S (ix_L X) + 112 < 2^63 -> 0 <= SPx ->
  In bs LBx -> blk_addr bs = il_As (ix_L X) -> blk_size bs = 7176 -> 0 < il_As (ix_L X) -> il_As (ix_L X) + 7176 < 2^63 ->
  0 <= il_NI (ix_L X) < 2^63 -> arr_len (ix_input X) = 0 ->
  In bu LBx -> blk_addr bu <= il_NO (ix_L X) -> il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= blk_addr bu + blk_size bu -> 0 < il_NO (ix_L X) -> blk_addr bu + blk_size bu < 2^63 ->
  0 <= put <= Z.of_nat (length (ix_rest0 X)) ->
  is_window_blk s = None ->
  iframeL X r m1 -> IREP m1 (ix_L X) s c -> iin m1 X -> iout m1 (ix_L X) (ix_rest0 X) c put ->
  iframeL X r m2 /\ IREP m2 (ix_L X) s c /\ iin m2 X /\ iout m2 (ix_L X) (ix_rest0 X) c put.
Proof.
  intros X s c r put LBx SPx m1 m2 bs bu HP SP1 SP2 S63 SP0 Hbs Ebs1 Ebs2 As0 As63 NI0 RIN0 Hbu Ebu1 Ebu2 NO0 Bu63 RPUT HB (retw & jf & j0 & FRM) [ZS ST] IN OUT.
  assert (STKC : forall lo hi, SPx <= lo -> hi < 2^63 -> W5U.U.Z_dview.agree_on lo hi m1 m2).
  { intros lo hi H1 H2. apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. left. lia. }
  split; [|split; [|split]].
  - exists retw, jf, j0.   (* [U] *) eapply W5U.U.Z_dview.rw_cells_agree; [exact FRM|]. apply STKC; [lia|].
    unfold iframe_cells. cbn [cells_size csize Nat.add]. lia.
  - split.
    + eapply izs_agree; [exact ZS|]. apply STKC; lia.
    + eapply IST_agree; [exact ST|]. split.
      * apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bs); [exact Hbs| lia].
      * intros NE. exfalso. apply NE. exact HB.
  - unfold iin in *. unfold u8ro in *. eapply W5U.U.Z_dview.bytes_at_agree; [exact IN|]. rewrite av8_length.
    apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. exfalso. lia.
  - unfold iout in *. eapply W5U.U.Z_dview.u8arr_agree; [exact OUT|]. rewrite iout_bytes_length by lia.
    apply (agree_iv LBx SPx); [exact HP| lia| lia|]. intros a Ha. right; right. apply (in_block_iv _ bu); [exact Hbu| lia].
Qed.

Section TOP.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (st : PState) (LB : list block) (S PI QO : Z) (inp old : list Z) (x : istream).
  Variables (w : option bptr) (Aw : Z) (sp_ : bptr) (As : Z) (p1 p2 : list byte) (lo B : Z) (errv canary : word).
  Variables (s_a : inflate_state) (Awl : Z) (ain aout : Z).
  Variable fl : Z.
  Hypothesis HFL : 0 <= fl <= 6.

  Notation ti := (zs_total_in (iz_z x)).
  Notation to := (zs_total_out (iz_z x)).
  Notation zc := (zi_zcallP inp x aout).
  Notation OW := (iblk_list w Awl (iwsz s_a) sp_ As).   (* [N4] the stream's window size *)   (* [RG] region form otherwise *)
  Notation L := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.mkIL S As Awl PI QO).
  Notation rest0 := (to_bytes old).
  Notation hasw := (match w with Some _ => true | None => false end).
  (** [N4] the call's window bits: the stream's wbits at 8..15; otherwise (the header window 0, no window yet) the zlib
      header's own (Zn_head0_pure.hd_len0, from the model's NEEDBITS at the call's entry W0), which the header's
      wbits := len makes the state's *)
  Definition wbX : Z := if (8 <=? is_wbits s_a) && (is_wbits s_a <=? 15) then is_wbits s_a else hd_len0 (W0 s_a zc).
  Lemma wbX_range : 8 <= wbX <= 15.
  Proof.
    unfold wbX. destruct (8 <=? is_wbits s_a) eqn:E1; destruct (is_wbits s_a <=? 15) eqn:E2; cbn [andb]; try apply hd_len0_range.
    apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
  Qed.
  Lemma wbX_win : 8 <= is_wbits s_a <= 15 -> wbX = is_wbits s_a.
  Proof.
    intros H. unfold wbX. replace (8 <=? is_wbits s_a) with true by (symmetry; apply Z.leb_le; lia).
    replace (is_wbits s_a <=? 15) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  Qed.
  Definition topX : ictx :=
    mkIX L fl lo (arr_of_list (zc_input zc)) rest0 hasw m sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
         wbX.   (* [N4] the call's window bits *)

  Hypothesis ENV : lx_env m st OW LB sp tp B lo errv canary.
  Hypothesis INC : PI = 0 /\ ain = 0 \/ exists b, In b LB /\ blk_addr b <= PI /\ PI + ain <= blk_addr b + blk_size b.
  Hypothesis INU : exists b, In b LB /\ blk_addr b <= QO /\ QO + aout <= blk_addr b + blk_size b.
  Hypothesis LCL : Prelim.zlength inp = ain.
  Hypothesis LUC : Prelim.zlength old = aout.
  Hypothesis RTI : 0 <= ti /\ 0 <= ain /\ ti < 2^64 /\ ain < 2^31.
  Hypothesis RNO : 0 <= aout /\ aout < 2^31.
  Hypothesis RTO : 0 <= to /\ to < 2^64.
  Hypothesis SEPCU : QO + aout <= PI \/ PI + ain <= QO.
  Hypothesis SIF : strm_in_frame sp S B.
  Hypothesis LOSP : lo <= bv_unsigned sp - Z_INFLATE_STACK.
  Hypothesis HWA : w <> None -> Awl = Aw.
  (* [N4] PATIq's window bits, needed before its section hypothesis: 8..15, or the header window 0 (no window) *)
  Hypothesis HWBR : 8 <= is_wbits s_a <= 15 \/ (is_flags s_a = -1 /\ is_window_blk s_a = None /\ is_wsize s_a = 0
                      /\ ((is_mode s_a = HEAD /\ is_wbits s_a = 0) \/ (is_mode s_a = BAD /\ (is_wbits s_a = 0 \/ 16 <= is_wbits s_a <= 23)))).
  Hypothesis HWBW : w <> None -> 8 <= is_wbits s_a <= 15.

  Lemma top_blocks :
    blk_ok As 7176 /\ As + 7176 <= lo
    /\ (forall b, In b LB -> apart As 7176 (blk_addr b) (blk_size b))
    /\ (w <> None -> blk_ok Awl (iwsz s_a) /\ Awl + iwsz s_a <= lo /\ apart As 7176 Awl (iwsz s_a)
                     /\ (forall b, In b LB -> apart Awl (iwsz s_a) (blk_addr b) (blk_size b)))
    /\ (forall b, In b LB -> 0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= lo).
  Proof.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
    pose proof alloc_ceiling_range as CR.
    assert (RB : forall b, In b (OW ++ LB) -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (HBR _ _ _ b HP Hb)).
    assert (INS : In (sp_, As, 7176) OW) by (unfold iblk_list; apply in_or_app; right; left; reflexivity).
    pose proof (RB _ (in_or_app _ _ _ (or_introl INS))) as (R1 & R2 & R3 & R4 & R5). cbn [blk_addr blk_size fst snd] in *.
    split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|].
    split. { intros b Hb. pose proof (heap_sep _ _ _ _ _ b HND HBD HP INS Hb) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart. lia. }
    split.
    { intros NE. pose proof (iwsz_range s_a (HWBW NE)) as HWR.   (* [N4] a window: 8..15 *)
      destruct w as [wp|] eqn:EW; [|exfalso; apply NE; reflexivity].
      assert (INW : In (wp, Awl, iwsz s_a) (iblk_list (Some wp) Awl (iwsz s_a) sp_ As)) by (unfold iblk_list; apply in_or_app; left; left; reflexivity).
      pose proof (RB _ (in_or_app _ _ _ (or_introl INW))) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn [blk_addr blk_size fst snd] in *.
      split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|]. split.
      - pose proof (HND _ _ _ HP) as ND. pose proof (HBD _ _ _ (sp_, As, 7176) (wp, Awl, iwsz s_a) HP (in_or_app _ _ _ (or_introl INS)) (in_or_app _ _ _ (or_introl INW))) as X.
        cbn [blk_id blk_addr blk_size fst snd] in X. unfold apart. apply X. intros E. subst wp.
        unfold iblk_list in ND. cbn [app map blk_id fst] in ND. inversion ND as [|? ? NI _]; subst. apply NI. left. reflexivity.
      - intros b Hb. pose proof (heap_sep _ _ _ _ _ b HND HBD HP INW Hb) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart. lia. }
    intros b Hb. pose proof (RB _ (in_or_app _ _ _ (or_intror Hb))) as (Q1 & Q2 & Q3 & Q4 & Q5). lia.
  Qed.

  Lemma top_lens : arr_len (arr_of_list (zc_input zc)) = ain /\ Z.of_nat (length rest0) = aout.
  Proof.
    split.
    - rewrite arr_len_of_list. unfold zi_zcallP. cbn [zc_input]. unfold ZIface.zlength. unfold Prelim.zlength in LCL. lia.
    - unfold Prelim.zlength in LUC. unfold to_bytes. rewrite length_map. lia.
  Qed.

  Lemma top_hasw : ix_hasw topX = true -> w <> None.
  Proof. cbn [ix_hasw topX]. destruct w; [discriminate| intros E; discriminate E]. Qed.

  Lemma top_ix_ok : ix_ok topX.
  Proof.
    destruct top_blocks as (BS & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & _ & LOG & _).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATE_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    unfold iwsz in BW.   (* [N4] the window as 2 ^ wbits, as ix_ok states it *)
    destruct INU as (bu & Hbu & EU1 & EU2). pose proof (BLB _ Hbu) as RU. pose proof (SEPS _ Hbu) as SU.
    destruct INC as [(EP0 & EA0)|(bc & Hbc & EC1 & EC2)].
    { destruct BS as (BS1 & _). unfold apart in *.
      constructor; cbn [topX ix_L ix_lo ix_sp ix_input ix_rest0 il_S il_As il_Aw il_NI il_NO ix_wb]; rewrite ?LI, ?LR; unfold apart.   (* [RG] N4's ix_wb *)
      - lia.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia.
      - lia.
      - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as ((Q1 & _) & Q2 & _). lia.
      - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as ((Q1 & _) & _). lia.
      - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as (_ & _ & _ & Q4). pose proof (Q4 _ Hbu) as Q. unfold apart in Q. lia.
      - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as (_ & _ & Q3 & _). unfold apart in Q3. lia.
      - exact wbX_range.   (* [RG] N4's xo_wb *)
      - (* [U] xo_al at P = 0 too *) destruct top_blocks as ((_ & A16 & _) & _). exact A16. }
    pose proof (BLB _ Hbc) as RC. pose proof (SEPS _ Hbc) as SC.
    destruct BS as (BS1 & _). unfold apart in *.
    constructor; cbn [topX ix_L ix_lo ix_sp ix_input ix_rest0 il_S il_As il_Aw il_NI il_NO ix_wb]; rewrite ?LI, ?LR; unfold apart.   (* [RG] N4's ix_wb *)
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as ((Q1 & _) & Q2 & _). lia.
    - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as (_ & _ & _ & Q4). pose proof (Q4 _ Hbc) as Q. unfold apart in Q. lia.
    - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as (_ & _ & _ & Q4). pose proof (Q4 _ Hbu) as Q. unfold apart in Q. lia.
    - intros HH. rewrite (wbX_win (HWBW (top_hasw HH))). destruct (BW (top_hasw HH)) as (_ & _ & Q3 & _). unfold apart in Q3. lia.
    - exact wbX_range.   (* [N4] xo_wb *)   (* [U-RG] ours, region names *)
    - (* [U] xo_al: the state block is 16-aligned (U blk_ok) *)
      destruct top_blocks as ((_ & A16 & _) & _). exact A16.
  Qed.

  Hypothesis ARMS : arms_okg fl.
  Hypothesis HARMS : harms_ok fl.   (* [N6] the gzip header's arms (Zn_infl_loop0) *)
  Hypothesis ADLER32 : adler32_stmt.
  Hypothesis UPDW_HAVE : updwin_have_stmt.
  Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.
  Hypothesis HWb : w = None <-> is_window_blk s_a = None.
  Hypothesis HZQ : izq m L (iz_z x).
  Hypothesis HIST : IST m L s_a.
  Hypothesis HIREL : IREL s_a x.
  Hypothesis HATY : ATY s_a.
  Hypothesis HPQ : PATIq s_a.
  Hypothesis PUB : rw_cells psegs m S (zs_pub PI ain ti QO aout to p1 p2).
  Hypothesis CARR : u8ro psegs m PI (av8 (arr_of_list inp) (arr_len (arr_of_list inp))).
  Hypothesis CBYT : Forall (fun c => 0 <= c < 256) inp.
  Hypothesis UARR : u8arr psegs m QO (to_bytes old).

  Lemma top_ZC : ZC zc.
  Proof.
    unfold ZC, zi_zcallP. cbn [zc_avail_out zc_input]. split; [lia|]. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. cbn [zc_input zi_zcallP] in LI.
    split; [rewrite LI; lia|]. unfold RefZApi.bytes_ok. exact CBYT.
  Qed.

  Lemma top_INV : INV s_a.
  Proof. destruct HIREL as (_ & _ & H & _). exact H. Qed.

  Lemma top_W0 : WINV (W0 s_a zc) /\ PHI (W0 s_a zc) < 64 * (ic_avail_in (w_c (W0 s_a zc)) + ic_avail_out (w_c (W0 s_a zc)) + 64)
                 /\ ATY (w_s (W0 s_a zc)) /\ LINV topX (W0 s_a zc).   (* [N4] LINV: PATG, or PATG0 at the header window 0 *)
  Proof.
    destruct (WINV_entry' s_a zc top_INV top_ZC) as [HW HPHI]. split; [exact HW|]. split; [exact HPHI|].
    split; [apply RefInflateSafeTY2.W0_aty; exact HATY|].
    destruct top_lens as (LI & LR). rewrite arr_len_of_list in LI.
    destruct HPQ as ([HPQ0|HPQh] & HBK).   (* [U] PATIq carries bk_ok *)   (* [U-RG] ours, region names *)
    2:{ (* [N6] a gzip header: PATGz at W0 *)
        right; right. pose proof HPQh as (_ & RW & _).
        apply W0_PATGz; [exact HPQh| reflexivity| rewrite LI; lia| cbn [topX ix_rest0 zc_avail_out zi_zcallP]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia|   (* [U-RG] ours, region names *)
                         | cbn [topX ix_wb]; rewrite (wbX_win RW); reflexivity| exact HBK].   (* [U] bk_ok *)
        cbn [topX ix_hasw]. split.
        + intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
        + intros HH E. destruct w as [wp|] eqn:EW; [|discriminate HH]. apply (proj2 HWb) in E. discriminate E. }
    destruct HWBR as [R|(F1 & NW & WS0 & HM0)].
    - left.
      apply W0_PATG; [exact HPQ0| reflexivity| rewrite LI; lia| cbn [topX ix_rest0 zc_avail_out zi_zcallP]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia|
                      | cbn [topX ix_wb]; rewrite (wbX_win R); reflexivity| exact HBK].   (* [N4]; [U] frz-w9 W0_PATG bk_ok *)
      cbn [topX ix_hasw]. split.
      + intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
      + intros HH E. destruct w as [wp|] eqn:EW; [|discriminate HH]. apply (proj2 HWb) in E. discriminate E.
    - (* [N4] the header window 0: PATG0 at W0, the call's window bits being the header's *)
      right; left. destruct HPQ0 as (Q1 & Q2 & Q3 & _ & _ & QL & QH & Q8).
      apply W0_PATG0; [destruct Q2 as [Q2|(NW0 & _)]; [exfalso; destruct HM0 as [(_ & Wz)|(_ & [Wz|Wz])]; lia| destruct Q1 as [E|E]; [exfalso; exact (NW0 E)| exact E]]| exact Q3|   (* [N7] *) exact F1| exact NW| exact WS0| | exact QL| exact QH| exact Q8| reflexivity| rewrite LI; lia
                      | cbn [topX ix_rest0 zc_avail_out zi_zcallP]; rewrite LR; reflexivity| cbn [topX ix_rest0]; rewrite LR; lia| | exact HBK].   (* [U] bk_ok *)   (* [U-RG] ours, region names *)
      + destruct HM0 as [(M & W0z)|(M & W)]; [left| right].
        * split; [exact M|]. split; [exact W0z|].
          unfold HDR0. destruct (NEEDBITS 16 (W0 s_a zc)); try exact I.
          cbn [topX ix_wb]. unfold wbX. rewrite W0z. reflexivity.
        * split; [exact M| exact W].
      + cbn [topX ix_hasw]. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. apply (proj2 HWb) in NW. discriminate NW.
  Qed.

  Lemma top_loop : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    evt psegs (LPOST0 topX (inf_loop ivar_ref fl (W0 s_a zc)))   (* [N4] LINV in the post *)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_INFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros. destruct top_W0 as (HW & HPHI & HA & HP). destruct top_lens as (LI & LR).
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & STK & _ & _ & _ & _ & MI).
    pose proof top_ix_ok as XO. pose proof top_INV as (HCORE & [HB1 HB2] & HMF).
    pose proof CARR as HIN. assert (LIN1 : ZIface.zlength (zc_input zc) = ain) by (cbn [zc_input zi_zcallP]; unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia).
    pose proof UARR as UM.
    destruct (Z.eq_dec PI 0) as [EP0|NP0].
    { assert (EA0 : ain = 0).
      { destruct INC as [(_ & E)|(b & Hb & E1 & E2)]; [exact E|].
        pose proof top_blocks as (_ & _ & _ & _ & BLB). pose proof (BLB _ Hb) as RB. lia. }
      eapply evt_cut.
      { eapply (inflate_prologueG0 topX s_a zc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m); cbn [topX ix_m0 ix_L ix_lo ix_sp ix_flush ix_rest0 ix_hasw il_NI il_NO].
        - reflexivity.
        - exact XO.
        - eapply izs_of_pub; [| exact HZQ| reflexivity| reflexivity].
          cbn [il_S il_NI il_NO icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out zc_strm zc_avail_out zi_zcallP].
          rewrite !Z.add_0_r. cbn [zc_input zi_zcallP] in LIN1. rewrite LIN1. exact PUB.
        - exact HIST.
        - unfold iin. cbn [topX ix_L ix_input il_NI]. exact HIN.
        - unfold iout. cbn [il_NO]. rewrite iout_bytes_0. exact UM.
        - exact STK.
        - exact MI.
        - intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
        - intros NE. cbn [topX ix_wb].   (* [RG] N4's wbits link in the NULL prologue too *)
          destruct HWBR as [R|(_ & NW & _)]; [rewrite (wbX_win R); reflexivity| exfalso; exact (NE NW)].
        - pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in *. lia.
        - lia.
        - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
        - cbn [zc_input zi_zcallP] in LIN1 |- *. rewrite LIN1. lia.
        - cbn [zc_avail_out zi_zcallP]. lia.
        - lia.
        - exact EP0.
        - cbn [zc_input zi_zcallP] in LIN1 |- *. rewrite LIN1. exact EA0.
        - destruct XO as [X1 _ _ X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_NO ix_rest0] in X1, X4. lia. }   (* [RG] N4's 12 fields *)
      intros ms1 (x26 & x12 & HL).   (* [U-RG] frz-w6 prologue post *)
      exact (inf_loop_of_arms0 fl ARMS HARMS topX (W0 s_a zc) x26 x12 ms1 eq_refl HL XO HW HA HP HPHI). }   (* [RG] N4 / N6 *)
    eapply evt_cut.
    { eapply (inflate_prologueG topX s_a zc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m); cbn [topX ix_m0 ix_L ix_lo ix_sp ix_flush ix_rest0 ix_hasw il_NI il_NO].
      - reflexivity.
      - exact XO.
      - eapply izs_of_pub; [| exact HZQ| reflexivity| reflexivity].
        cbn [il_S il_NI il_NO icall_of_zcall ic_next_in ic_avail_in ic_total_in ic_next_out ic_avail_out ic_total_out zc_strm zc_avail_out zi_zcallP].
        rewrite !Z.add_0_r. cbn [zc_input zi_zcallP] in LIN1. rewrite LIN1. exact PUB.
      - exact HIST.
      - unfold iin. cbn [topX ix_L ix_input il_NI]. exact HIN.
      - unfold iout. cbn [il_NO]. rewrite iout_bytes_0. exact UM.
      - exact STK.
      - exact MI.
      - intros NE. destruct w as [wp|] eqn:EW; [reflexivity|]. exfalso. apply NE. apply HWb. reflexivity.
      - intros NE. cbn [topX ix_wb].   (* [N4] the prologue's wbits link, under a window *)
        destruct HWBR as [R|(_ & NW & _)]; [rewrite (wbX_win R); reflexivity| exfalso; exact (NE NW)].
      - pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM, SYNC in *. lia.
      - lia.
      - split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 HB2)|]. apply Z.pow_le_mono_r; lia.
      - cbn [zc_input zi_zcallP] in LIN1 |- *. rewrite LIN1. lia.
      - cbn [zc_avail_out zi_zcallP]. lia.
      - lia.
      - destruct XO as [X1 _ X3 _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_NI ix_input] in X1, X3. lia.
      - destruct XO as [X1 _ _ X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_NO ix_rest0] in X1, X4. lia. }
    intros ms1 (x26 & x12 & HL).
    (* [U] the U loop entry takes two words (x26, x12); frz-w6's prologue post (        Zg_infl_pro ba4d97f6) names both
       (x12 is the U jump-table base, not the mode) *)
    exact (inf_loop_of_arms0 fl ARMS HARMS topX (W0 s_a zc) x26 x12 ms1 eq_refl HL XO HW HA HP HPHI).
  Qed.

  Definition lv_S0 (w' : iw) := s_rest (w_s w') (w_r w').
  Definition lv_C0 (w' : iw) := c_rest (w_c w') (w_r w').
  Definition lv_o (w' : iw) := ir_out (w_r w') - ir_left (w_r w').
  Definition asked (stop : istop) (w' : iw) : bool :=
    match stop with SRet _ => false | SLeave => lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w') && no_window (w_s (lv_w w')) end.
  Definition fin_w (stop : istop) (w' : iw) : iw :=
    match stop with
    | SRet _ => w'
    | SLeave => if lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')
                then mkW (updw_core (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (w_c (lv_w w')) (w_r w')
                else lv_w w'
    end.
  Definition fin_rc (stop : istop) (w' : iw) : Z :=
    match stop with
    | SRet rc => rc
    | SLeave => ret_model fl (wrap32 (ir_in (w_r w') - ir_have (w_r w'))) (wrap32 (ir_out (w_r w') - ir_left (w_r w'))) (w_r w')
    end.

  Lemma top_wfacts : forall w', WINV w' -> PATG topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    destruct HP as (Pw & Pwb & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _) & _). cbn [w_s w_c w_r topX ix_input ix_rest0] in *.
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    (* [N4] the window at the stream's wbits (was 15 / 32768) *)
    assert (HWBs : 8 <= is_wbits s <= 15) by (cbn [ix_wb] in Pwb; rewrite Pwb; exact wbX_range).
    pose proof (iwsz_range s HWBs) as HWRs.
    assert (WF0 : WFACTS s).
    { unfold WFACTS, uw_wnext0, uw_whave0. split; [exact HWBs|].
      split; [intros NE; rewrite (C3 NE); unfold iwsz; apply shl32_1_pow; lia|].
      destruct (Z.eqb_spec (is_wsize s) 0) as [E|NE];
        [split; [lia|]; split; [lia|]
        | pose proof (C3 NE) as E3; rewrite (shl32_1_pow (is_wbits s)) in E3 by lia; change (2 ^ is_wbits s) with (iwsz s) in E3;
          pose proof (C7 NE); split; [lia|]; split; [lia|]];
        intros NB; destruct (C2 NB) as [E2 _]; rewrite E2; unfold iwsz; apply shl32_1_pow; lia. }
    split. { destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); exact WF0. }
    split; [lia|]. split. { destruct WF0 as (_ & W2 & _). destruct (Z.eq_dec (is_wsize s) 0); [lia| rewrite (W2 n); lia]. }
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  (** [N6] top_wfacts at a gzip header (PATGz): the same facts, from PATGz's own conjuncts *)
  Lemma top_wfacts_z : forall w', WINV w' -> PATGz topX w' ->
    WFACTS (w_s (lv_w w')) /\ 16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    destruct HP as (Pw & Pwb & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _) & _). cbn [w_s w_c w_r topX ix_input ix_rest0] in *.
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _).
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    assert (HWBs : 8 <= is_wbits s <= 15) by (cbn [ix_wb] in Pwb; rewrite Pwb; exact wbX_range).
    pose proof (iwsz_range s HWBs) as HWRs.
    assert (WF0 : WFACTS s).
    { unfold WFACTS, uw_wnext0, uw_whave0. split; [exact HWBs|].
      split; [intros NE; rewrite (C3 NE); unfold iwsz; apply shl32_1_pow; lia|].
      destruct (Z.eqb_spec (is_wsize s) 0) as [E|NE];
        [split; [lia|]; split; [lia|]
        | pose proof (C3 NE) as E3; rewrite (shl32_1_pow (is_wbits s)) in E3 by lia; change (2 ^ is_wbits s) with (iwsz s) in E3;
          pose proof (C7 NE); split; [lia|]; split; [lia|]];
        intros NB; destruct (C2 NB) as [E2 _]; rewrite E2; unfold iwsz; apply shl32_1_pow; lia. }
    split. { destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); exact WF0. }
    split; [lia|]. split. { destruct WF0 as (_ & W2 & _). destruct (Z.eq_dec (is_wsize s) 0); [lia| rewrite (W2 n); lia]. }
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  Lemma lv_cond_v : forall s c r, 0 <= ir_out r - ir_left r < 2^32 ->
    lv_cond fl (s_rest s r) (c_rest c r) r = lv_condv fl (is_mode s) (is_wsize s) (ir_out r - ir_left r).
  Proof.
    intros s c r H. unfold lv_cond, lv_condv, s_rest, c_rest.
    cbn [is_wsize is_mode iset_bits iset_hold ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out].
    rewrite wrap32_id by lia. reflexivity.
  Qed.

  (** [N4] lv_w keeps the window bits (the wbits row of lvw_fields below) *)
  Lemma lvw_wbits : forall w', is_wbits (w_s (lv_w w')) = is_wbits (w_s w').
  Proof.
    intros [s c r]. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); reflexivity.
  Qed.

  (** [N4] top_wfacts' facts that do not need the window's (WFACTS), at LINV (PATG or the header window 0's PATG0) *)
  Lemma top_wfacts_gen : forall w', WINV w' -> LINV topX w' ->
    16180 <= is_mode (w_s w') <= 16211 /\ 0 <= is_wsize (w_s w') <= 32768
    /\ 0 <= lv_o w' <= aout /\ lv_o w' <= ir_put (w_r w') /\ 0 <= ir_put (w_r w') <= aout /\ 0 <= ir_left (w_r w') <= aout /\ 0 <= ir_have (w_r w') <= ain
    /\ is_window_blk (w_s (lv_w w')) = is_window_blk (w_s w') /\ is_mode (w_s (lv_w w')) = is_mode (w_s w') /\ is_wsize (w_s (lv_w w')) = is_wsize (w_s w')
    /\ ic_next_out (w_c (lv_w w')) = ir_put (w_r w') /\ ic_outbuf (w_c (lv_w w')) = ic_outbuf (w_c w').
  Proof.
    intros [s c r] HW HP. destruct top_lens as (LI & LR).
    destruct (LINV_leave topX (mkW s c r) top_ix_ok HW HP) as (Pw & _ & _ & _ & _ & _ & Pin & Pin1 & Pout & Pout1 & _ & (_ & _ & POL & _ & _) & RWS).
    destruct HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r topX ix_input ix_rest0] in *.
    destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & _ & _ & _).
    rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM. unfold HEAD, MEM in RM.
    unfold lv_w, lv_o. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst snd].
    split; [lia|]. split; [exact RWS|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  Lemma top_noask : forall stop w' ms1,
    LPOST0 topX (stop, w') ms1 -> asked stop w' = false ->   (* [N4] LPOST0: LINV *)
    ir_in (w_r w') = arr_len (ic_input (w_c w')) -> - 2^31 <= ir_ret (w_r w') < 2^31 ->
    evt psegs (fun ms' => exists W, (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) /\ IFIN W topX (fin_rc stop w') (fin_w stop w') ms') ms1.
  Proof.
    intros stop w' ms1 (HST & HW' & HA' & HPL) HASK HIN HRR. cbn [fst snd] in *.
    pose proof top_ix_ok as XO. destruct top_lens as (LI & LR).
    destruct stop as [|rc]; cbn [fin_w fin_rc].
    2:{ eapply evt_mono; [exact (epilogue_spec topX rc w' ms1 HST XO)|]. intros ms' H. exists (ix_W topX). split; [left; reflexivity| exact H]. }
    destruct (top_wfacts_gen w' HW' HPL) as (RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB).
    assert (RIN : 0 <= ir_in (w_r w') < 2^31).
    { rewrite HIN. destruct (LINV_leave _ _ XO HW' HPL) as (_ & _ & _ & _ & _ & _ & Pin & _). rewrite Pin. cbn [topX ix_input]. rewrite LI. lia. }
    eapply evt_cut; [exact (leave_preG ADLER32 topX w' ms1 HST XO HW' HA' HPL HIN)|]. intros ms2 (x12a & H2).
    eapply evt_cut.
    { eapply (leave_decideG (ix_W topX) topX (lv_w w') (is_mode (w_s w')) x12a (is_wsize (w_s w')) (lv_o w') ms2 H2); cbn [lv_w w_r topX ix_flush]; unfold lv_o in *; try lia; reflexivity. }
    intros ms3 (x12 & x14 & H3). cbn [topX ix_flush] in H3. fold topX in H3.
    rewrite <- (lv_cond_v (w_s w') (w_c w') (w_r w')) in H3 by (unfold lv_o in RO; lia).
    fold (lv_S0 w') (lv_C0 w') in H3.
    destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')) eqn:EC.
    -
      assert (EB' : exists b, is_window_blk (w_s (lv_w w')) = Some b).
      { unfold asked in HASK. rewrite EC in HASK. cbn [andb] in HASK. unfold no_window in HASK.
        destruct (is_window_blk (w_s (lv_w w'))) as [b|]; [exists b; reflexivity| discriminate HASK]. }
      destruct EB' as (b & EB).
      (* [N4] a window: the header window 0's PATG0 has none; [N6] PATG or a gzip header's PATGz give the same facts *)
      assert (WX : WFACTS (w_s (lv_w w')) /\ ix_hasw topX = true /\ is_wbits (w_s w') = ix_wb topX).
      { destruct HPL as [HP'|[HP0|HPz]].
        - destruct (top_wfacts w' HW' HP') as (WF1 & _). split; [exact WF1|]. split; [|exact (PATG_wb _ _ HP')].
          destruct HP' as (_ & _ & _ & _ & _ & Pwin & _). apply Pwin. rewrite <- EWB, EB. discriminate.
        - exfalso. destruct HP0 as (_ & _ & _ & _ & _ & NW & _). rewrite EWB, NW in EB. discriminate EB.
        - destruct (top_wfacts_z w' HW' HPz) as (WF1 & _). split; [exact WF1|]. split; [|destruct HPz as (_ & Pwb & _); exact Pwb].
          destruct HPz as (_ & _ & _ & _ & _ & _ & _ & _ & Pwin & _). apply Pwin. rewrite <- EWB, EB. discriminate. }
      destruct WX as (WF1 & HASW & WB).
      eapply evt_cut.
      { eapply (leave_call_haveG UPDW_HAVE topX (lv_w w') b _ x12 x14 (lv_o w') ms3 H3 XO HASW EB WF1); cbn [lv_w w_r w_c]; try lia.
        - rewrite lvw_wbits. exact WB.   (* [N4] *)
        - exact ENO.
        - cbn [topX ix_rest0]. rewrite LR. lia. }
      intros ms4 (x10' & x12' & x15' & x19' & x25' & H4). cbn [lv_w w_s w_c w_r] in H4.
      eapply evt_mono.
      { eapply (leave_tail (ix_WF topX) topX _ x10' x12' x15' x19' x25' ms4 H4 XO); cbn [w_r topX ix_flush]; unfold lv_o in *; lia. }
      intros ms' H. exists (ix_WF topX). split; [right; split; [reflexivity| exact (top_hasw HASW)]|]. cbn [w_r topX ix_flush] in H. fold topX in H.
      unfold lv_w in EOB. cbn [w_c] in EOB. rewrite EOB in H. exact H.
    - eapply evt_mono.
      { eapply (leave_tail (ix_W topX) topX (lv_w w') _ x12 _ _ _ ms3 H3 XO); cbn [lv_w w_r topX ix_flush]; unfold lv_o in *; lia. }
      intros ms' H. exists (ix_W topX). split; [left; reflexivity|]. cbn [lv_w w_r topX ix_flush] in H. fold topX in H. exact H.
  Qed.

  (* W5R edit (unit-d           ): top_ask_pre commented out (it walks into zcalloc); top_ask_preR below stops at
     rt_zalloc's entry.
  Lemma top_ask_pre : forall w' ms1,
    LPOST topX (SLeave, w') ms1 -> asked SLeave w' = true ->
    ir_in (w_r w') = arr_len (ic_input (w_c w')) ->
    evt psegs (ILVM (ix_W topX) topX (lv_w w') PC_MALLOC (wz 32768) (fun _ => True)) ms1.
  Proof.
    intros w' ms1 (HST & HW' & HA' & HP') HASK HIN. cbn [fst snd] in *.
    pose proof top_ix_ok as XO. destruct top_lens as (LI & LR).
    destruct (top_wfacts w' HW' HP') as (WF1 & RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB).
    unfold asked in HASK. apply andb_prop in HASK. destruct HASK as [EC ENW].
    assert (EB : is_window_blk (w_s (lv_w w')) = None) by (unfold no_window in ENW; destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]).
    eapply evt_cut; [exact (leave_preG ADLER32 topX w' ms1 HST XO HW' HA' HP' HIN)|]. intros ms2 (x12a & H2).
    eapply evt_cut.
    { eapply (leave_decideG (ix_W topX) topX (lv_w w') (is_mode (w_s w')) x12a (is_wsize (w_s w')) (lv_o w') ms2 H2); cbn [lv_w w_r topX ix_flush]; unfold lv_o in *; try lia; reflexivity. }
    intros ms3 (x12 & x14 & H3). cbn [topX ix_flush] in H3. fold topX in H3.
    rewrite <- (lv_cond_v (w_s w') (w_c w') (w_r w')) in H3 by (unfold lv_o in RO; lia).
    fold (lv_S0 w') (lv_C0 w') in H3. rewrite EC in H3.
    eapply (leave_call_to_malloc topX (lv_w w') x12 _ ms3 H3 XO EB (proj1 WF1)); cbn [lv_w w_r w_c]; try lia.
    - exact ENO.
    - cbn [topX ix_rest0]. rewrite LR. lia.
  Qed.
  end of the W5R edit *)

  Lemma top_ask_preR : forall w' ms1,
    (ILEAVE topX w' ms1 /\ WINV w' /\ ATY (w_s w') /\ PATG topX w') -> asked SLeave w' = true ->   (* [N6] was LPOST (PATI) *)
    ir_in (w_r w') = arr_len (ic_input (w_c w')) ->
    evt psegs (ILVMz (ix_W topX) topX (lv_w w') (fun _ => True)) ms1.
  Proof.
    intros w' ms1 (HST & HW' & HA' & HP') HASK HIN. cbn [fst snd] in *.
    pose proof top_ix_ok as XO. destruct top_lens as (LI & LR).
    destruct (top_wfacts w' HW' HP') as (WF1 & RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB).
    unfold asked in HASK. apply andb_prop in HASK. destruct HASK as [EC ENW].
    assert (EB : is_window_blk (w_s (lv_w w')) = None) by (unfold no_window in ENW; destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]).
    eapply evt_cut; [exact (leave_preG ADLER32 topX w' ms1 HST XO HW' HA' (LINV_of_PATG _ _ HP') HIN)|]. intros ms2 (x12a & H2).
    eapply evt_cut.
    { eapply (leave_decideG (ix_W topX) topX (lv_w w') (is_mode (w_s w')) x12a (is_wsize (w_s w')) (lv_o w') ms2 H2); cbn [lv_w w_r topX ix_flush]; unfold lv_o in *; try lia; reflexivity. }
    intros ms3 (x12 & x14 & H3). cbn [topX ix_flush] in H3. fold topX in H3.
    rewrite <- (lv_cond_v (w_s w') (w_c w') (w_r w')) in H3 by (unfold lv_o in RO; lia).
    fold (lv_S0 w') (lv_C0 w') in H3. rewrite EC in H3.
    eapply (leave_call_to_zalloc topX (lv_w w') _ x12 x14 ms3 H3 XO EB (proj1 WF1)); cbn [lv_w w_r w_c]; try lia.
    - exact ENO.
    - cbn [topX ix_rest0]. rewrite LR. lia.
  Qed.

  Lemma c_rest_proj : forall c r, ic_outbuf (c_rest c r) = ic_outbuf c /\ ic_next_out (c_rest c r) = ir_put r
    /\ ic_avail_out (c_rest c r) = ir_left r /\ ic_avail_in (c_rest c r) = ir_have r.
  Proof. intros. unfold c_rest. repeat split; reflexivity. Qed.

  Lemma top_model_noask : forall stop w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> LINV topX w' -> asked stop w' = false ->   (* [N4] LINV *)
    inflate_p ans s_a zc fl = ((w_s (fin_w stop w'), zret_of_icall (w_c (fin_w stop w')) (fin_rc stop w')), false).
  Proof.
    intros stop w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc fl (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct stop as [|rc]; [|reflexivity]. cbn [fin_w fin_rc].
    destruct (top_wfacts_gen w' HW' HP') as (_ & _ & RO & _).
    destruct (c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, lv_S0, lv_C0 in HASK. unfold lv_S0, lv_C0. rewrite Q1, Q2, Q3, Q4.
    unfold lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    unfold lv_w. cbn [w_s w_c].
    destruct (lv_cond fl (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')) eqn:EC; [|reflexivity].
    cbn [andb w_s w_c] in HASK |- *. unfold uw_pure, no_window. unfold no_window, lv_w in HASK. cbn [w_s] in HASK.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [reflexivity| discriminate HASK].
  Qed.

  Definition fin_c (stop : istop) (w' : iw) : icall := match stop with SRet _ => w_c w' | SLeave => w_c (lv_w w') end.

  Lemma top_cfacts : forall stop w',
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> LINV topX w' ->   (* [N4] LINV *)
    (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
    let c_f := fin_c stop w' in
    ic_avail_in c_f = ain - ic_next_in c_f /\ 0 <= ic_next_in c_f <= ain /\ ic_avail_out c_f = aout - ic_next_out c_f /\ 0 <= ic_next_out c_f <= aout
    /\ ic_next_out c_f = ir_put (w_r w') /\ ic_total_out c_f = wrap64 (to + ic_next_out c_f)
    /\ (fin_rc stop w' = Z_OK -> ic_total_in c_f = wrap64 (ti + ic_next_in c_f))
    /\ ic_outbuf c_f = ic_outbuf (w_c w') /\ ir_in (w_r w') = arr_len (ic_input (w_c w')) /\ - 2^31 <= ir_ret (w_r w') < 2^31.
  Proof.
    intros stop w' EL HW' HP' HRST. cbv zeta.
    destruct top_lens as (LI & LR). destruct top_W0 as (HW0 & HPHI & _ & _).
    pose proof top_ix_ok as XO. destruct XO as [_ _ X3 X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_input ix_rest0 il_NI il_NO] in X3, X4. rewrite LI in X3. rewrite LR in X4.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _).
    pose proof top_blocks as (_ & _ & _ & _ & BLB). destruct INU as (bu & Hbu & EU1 & EU2).
    pose proof (BLB _ Hbu) as RU.
    assert (RLO : lo < 2^63). { destruct SIF as (SF1 & SF2 & _). unfold Z_INFLATE_STACK, RMALLOC_STACK, ZS_SIZEOF in *. lia. }
    pose proof (inf_loop_fi ti (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) fl (W0 s_a zc) (W0_FI s_a zc)) as HFI.
    rewrite EL in HFI. cbn [fst snd] in HFI.
    (* [14] as W5N at 1.4 (W5P Zg_inflate_top at 1.4): a direct return keeps FIR (no total_in cell); a leave keeps the full FI *)
    assert (HFR : FIR (ZIface.zlength (zc_input zc)) (ZIface.zlength (zc_input zc)) w').
    { destruct stop as [|rc]; [exact (FI_FIR _ _ _ _ HFI) | exact (proj1 HFI)]. }
    destruct HFR as (FI2 & FI3 & FI4).
    assert (EIN : ir_in (w_r w') = arr_len (ic_input (w_c w'))) by (rewrite FI2, FI3; reflexivity).
    pose proof HW' as (_ & HREGS & _). destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
    destruct (LINV_leave _ _ top_ix_ok HW' HP') as (_ & _ & _ & _ & _ & _ & Pin & _ & Pout & _). cbn [w_s w_c w_r topX ix_input ix_rest0] in Pin, Pout. rewrite Pin, LI in Rnh. rewrite Pout, LR in Rpl.
    destruct (Z.eq_dec (is_mode s_a) MEM) as [EM|NM].
    -
      rewrite (inf_loop_MEM fl (W0 s_a zc)) in EL.
      2:{ unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      2:{ cbn [W0 w_c icall_of_zcall ic_avail_in]. unfold ZIface.zlength. lia. }
      2:{ cbn [W0 w_c icall_of_zcall ic_avail_out zc_avail_out zi_zcallP]. lia. }
      injection EL as <- <-. cbn [fin_c fin_rc W0 w_c w_r icall_of_zcall ic_avail_in ic_next_in ic_avail_out ic_next_out ic_total_out ic_total_in ic_outbuf ic_input ir_put ir_in ir_ret zc_strm zc_avail_out zi_zcallP].
      rewrite arr_len_of_list in LI |- *. cbn [zc_input zi_zcallP] in LI. rewrite LI. unfold Z_MEM_ERROR, Z_OK.
      rewrite ?Z.add_0_r. try (rewrite (wrap64_id to) by lia).
      repeat split; try lia; try reflexivity; try (intros E; discriminate E).
    - assert (HBK : BK aout to (W0 s_a zc)).
      { unfold BK, caseA, W0. cbn [w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out zc_strm zc_avail_out zi_zcallP]. unfold arr_make. rewrite arr_len_init.
        pose proof top_INV as (_ & _ & HMF). pose proof (RefInflateSafeS2.MF_mode_range _ _ _ _ HMF) as RM.
        split; [reflexivity|]. unfold s_entry. destruct (Z.eqb_spec (is_mode s_a) TYPE) as [E|E]; cbn [is_mode iset_mode];
          (split; [unfold TYPEDO, MEM in *; lia|]); (split; [unfold TYPEDO, SYNC, MEM in *; lia|]); left; split; reflexivity. }
      pose proof (inf_loop_bk fl aout to (W0 s_a zc) HW0 HBK HPHI) as HB. rewrite EL in HB. destruct HB as (_ & HBK' & HRET).
      destruct stop as [|rc]; cbn [fin_c fin_rc].
      + destruct HFI as (FI1 & _). cbn [zc_strm zi_zcallP] in FI1.   (* [14] *)
        destruct w' as [s' c' r']. unfold lv_w. cbn [w_s w_c w_r] in *.
        destruct (final_leave_factsM s' c' r' ti to aout (proj1 (proj2 HW')) HBK' FI1 EIN) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
        rewrite F1, F2, F3, F4, F5, F6, F7. repeat split; try lia; try reflexivity; try (intros _; reflexivity); try exact EIN.
      + destruct HRET as [ERC _]. destruct (HRST ERC) as (R1 & R2 & R3 & R4 & R5).
        destruct HBK' as (_ & _ & _ & BC). rewrite R1, R2, R3, R4, R5.
        assert (ETO : ic_total_out (w_c w') = to).
        { destruct BC as [(A1 & _)|(A1 & _)]; [exact A1|]. rewrite A1, R5, Z.add_0_r. apply wrap64_id. lia. }
        rewrite ETO. rewrite ERC. unfold Z_NEED_DICT, Z_OK. rewrite ?Z.add_0_r. try (rewrite (wrap64_id to) by lia).
        repeat split; try lia; try exact EIN; try (intros E; discriminate E).
  Qed.

  Lemma top_data : forall (Xf : ictx) W s_f c_f r_f m' (w_f : option bptr) (Awf : Z) s_c',
    IMEMF W Xf (mkW s_f c_f r_f) m' ->
    ix_L Xf = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.mkIL S As Awf PI QO ->
      ix_rest0 Xf = rest0 ->
    ir_put r_f = ic_next_out c_f -> ic_avail_in c_f = ain - ic_next_in c_f -> ic_avail_out c_f = aout - ic_next_out c_f -> 0 <= ic_next_out c_f <= aout ->
    ic_next_out c_f <= arr_len (ic_outbuf c_f) ->
    IREL s_f (mkIZ s_c' (zstrm_of_icall c_f)) -> ATY s_f -> PATIq s_f -> (w_f = None <-> is_window_blk s_f = None) ->
    (exists p1' p2', rw_cells psegs m' S (zs_pub (PI + ic_next_in c_f) (ain - ic_next_in c_f) (ic_total_in c_f) (QO + ic_next_out c_f)
                                               (aout - ic_next_out c_f) (ic_total_out c_f) p1' p2'))
    /\ zr_i_def m' S (iblk_list w_f Awf (iwsz s_f) sp_ As) (mkIZ s_c' (zstrm_of_icall c_f))   (* [N4] *)
    /\ u8arr psegs m' QO (to_bytes (zstore old 0 (arr_slice (ic_outbuf c_f) 0 (ic_next_out c_f)))).   (* [RG] region form *)
  Proof.
    intros Xf W s_f c_f r_f m' w_f Awf s_c' (STK & [ZS ST] & IN & OUT & MI & MU & WM) EL ER EP E1 E3 RNO' ELOB HI HA HPq HWf.
    cbn [w_s w_c w_r] in *. rewrite EL, ER in *. rewrite EP in OUT.
    destruct (izs_to_pub _ _ _ ZS) as ((q1 & q2 & PUB') & ZQ). cbn [il_S il_NI il_NO] in PUB'.
    split; [|split].
    - exists q1, q2. rewrite E1, E3 in PUB'. exact PUB'.
    - exists s_f, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.mkIL S As Awf PI
      QO), w_f, sp_. cbn [il_S il_As il_Aw iz_z].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact HWf|]. split; [split; [exact ZQ| exact ST]|]. split; [exact HI|]. split; [exact HA| exact HPq].
    - unfold iout in OUT. cbn [il_NO] in OUT.
      apply (room_joinR m' QO old aout c_f (ic_next_out c_f)); [lia| exact LUC| exact ELOB| exact OUT].
  Qed.

  Lemma lvw_fields : forall w', let s1 := w_s (lv_w w') in let s := w_s w' in
    is_wrap s1 = is_wrap s /\ is_wbits s1 = is_wbits s /\ is_head s1 = is_head s /\ is_flags s1 = is_flags s /\ is_mode s1 = is_mode s
    /\ is_last s1 = is_last s /\ is_havedict s1 = is_havedict s /\ is_window s1 = is_window s /\ is_window_blk s1 = is_window_blk s.
  Proof.
    intros [s c r]. cbv zeta. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); repeat split; reflexivity.
  Qed.

  Lemma top_hasw_iff : forall w', PATG topX w' -> (w = None <-> is_window_blk (w_s w') = None).
  Proof.
    intros w' (_ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW) & _). cbn [topX ix_hasw] in Pwin, PHW. split.
    - intros E. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)). rewrite E in Pwin. discriminate Pwin.
    - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
  Qed.

  Lemma updw_core_cb : forall s src e cp, is_check (updw_core s src e cp) = is_check s /\ is_bits (updw_core s src e cp) = is_bits s.
  Proof.
    intros s src e cp. unfold updw_core, sA. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      cbn [is_check is_bits iset_window iset_whave iset_wnext iset_wsize]; split; reflexivity.
  Qed.

  (* [U] bk_ok rides every exit: the leave (lv_w) and the window update (updw_core) keep state->back *)
  Lemma lvw_back : forall w', is_back (w_s (lv_w w')) = is_back (w_s w').
  Proof.
    intros [s c r]. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out (c_rest c r)) =? 0)); reflexivity.
  Qed.
  Lemma updw_core_back : forall s src e cp, is_back (updw_core s src e cp) = is_back s.
  Proof.
    intros s src e cp. unfold updw_core, sA. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      cbn [is_back iset_window iset_whave iset_wnext iset_wsize]; reflexivity.
  Qed.

  (** [N6] a gzip stream's check stays a crc32 value: at PATG (FL0's GZS), and across the leave's UPDATE_CHECK over
      the call's output bytes *)
  Lemma PATG_gz_check : forall X s c r, PATG X (mkW s c r) -> GZF (is_flags s) -> 0 <= is_check s < 2^32.
  Proof.
    intros X s c r (_ & _ & _ & P4 & _) (G1 & _). cbn [w_s w_r] in *.
    destruct P4 as [[[F0|(_ & K)]|(_ & F0r)]|(F1 & _)]; [lia| exact K| lia| lia].   (* [N7] FLW *)
  Qed.

  Lemma lvw_check_gz : forall s c r, GZF (is_flags s) -> 0 <= is_check s < 2^32 ->
    0 <= ir_out r - ir_left r <= ir_put r -> ir_put r < 2^31 -> (forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c) i < 256) ->
    0 <= is_check (w_s (lv_w (mkW s c r))) < 2^32.
  Proof.
    intros s c r (G1 & _) K OR OP OB. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = ir_out r - ir_left r).
    { unfold c_rest. cbn [ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out]. apply wrap32_id. lia. }
    rewrite EO.
    destruct (negb (Z.land (is_wrap (s_rest s r)) 4 =? 0) && negb (ir_out r - ir_left r =? 0)).
    - cbn [is_check iset_check]. unfold UPDATE_CHECK_bytes, s_rest. cbn [is_flags iset_bits iset_hold iset_total].
      replace (negb (is_flags s =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros
        b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact
        Hb].
      intros i Hi. unfold c_rest in Hi |- *. cbn [ic_outbuf ic_next_out icset_avail_in icset_next_in icset_avail_out icset_next_out] in Hi |- *.
      apply OB. lia.
    - unfold s_rest. cbn [is_check iset_total iset_bits iset_hold]. exact K.
  Qed.

  Lemma top_succ_noask : forall stop w', WINV w' -> PATG topX w' -> asked stop w' = false ->
    PATIq (w_s (fin_w stop w')) /\ (w = None <-> is_window_blk (w_s (fin_w stop w')) = None)
    /\ is_wbits (w_s (fin_w stop w')) = wbX.   (* [N4] the window bits stay the call's *)
  Proof.
    intros stop w' HW' HP' HASK. pose proof (top_hasw_iff w' HP') as HIFF.
    pose proof (PATG_wb _ _ HP') as PW. cbn [topX ix_wb] in PW.   (* [N4] *)
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & POW & POL & _) & _).
    assert (HIFF1 : w = None <-> is_window_blk (w_s (lv_w w')) = None) by (rewrite F9; exact HIFF).
    assert (HPQ' : forall s_f, is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
                    is_mode s_f = is_mode (w_s w') -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') ->
                    (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
                    (GZF (is_flags (w_s w')) -> 0 <= is_check s_f < 2^32) ->   (* [N6] the check *)
                    is_back s_f = is_back (w_s w') -> PATIq s_f).   (* [U] frz-w5 PATIq_of_PATG's last premise *)
    { intros s_f E1 E2 E3 E4 E5 E6 E7 HB HCK EBK. destruct w' as [s' c' r']. exact (PATIq_of_PATG topX s' c' r' s_f HP' wbX_range E1 E2 E3 E4 (or_introl E5) E6 E7 HB HCK EBK). }
    pose proof (lvw_back w') as F10.   (* [U] *)
    assert (HCK0 : GZF (is_flags (w_s w')) -> 0 <= is_check (w_s (lv_w w')) < 2^32).
    { intros GZ. destruct (top_wfacts w' HW' HP') as (_ & _ & _ & _ & _ & RP0 & _). destruct w' as [s' c' r']. cbn [w_s w_c w_r] in *.
      apply lvw_check_gz; [exact GZ| exact (PATG_gz_check topX s' c' r' HP' GZ)| exact POL| lia| exact POB]. }
    destruct stop as [|rc]; cbn [fin_w].
    2:{ split; [|split; [exact HIFF| exact PW]]. apply HPQ'; try reflexivity; [exact POW|].
        intros GZ. destruct w' as [s' c' r']. exact (PATG_gz_check topX s' c' r' HP' GZ). }
    destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')) eqn:EC; cbn [w_s].
    2:{ split; [|split; [exact HIFF1| rewrite F2; exact PW]]. apply HPQ'; try assumption. rewrite F8. exact POW. }   (* [U] F10 by assumption *)
    destruct (top_wfacts _ HW' HP') as ((Hwb & Hws & Hwn & Hwh & _) & _ & _ & RO & ROP & _).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zg_inflate_glue.updw_core_facts
      (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w') Hwb Hws Hwn Hwh ltac:(lia)
                ltac:(rewrite F8; exact POW) ltac:(intros j Hj; apply POB; unfold lv_o in *; lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    destruct (updw_core_cb (w_s (lv_w w')) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) as (GC & _).
    split; [| split; [rewrite G9; exact HIFF1| rewrite G2, F2; exact PW]].
    apply HPQ'; [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4| rewrite G5; exact F5| rewrite G6; exact F6| rewrite G7; exact F7| exact G8
                | rewrite GC; exact HCK0| rewrite updw_core_back; exact F10].   (* [U] *)
  Qed.

  Lemma top_pres_core : forall W m',
    (forall a, 0 <= a < 2^64 -> outside W a -> (bv_unsigned sp <= a \/ in_block LB a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000 /\ ~ ralloc_static a)) ->
               m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) ->
    lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF); (QO, QO + aout)] m m'.
  Proof.
    intros W m' AG HWc a Ra (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    assert (OUTW : outside W a).
    { assert (CL : bv_unsigned sp <= a \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000).
      { destruct HC as [H|[H|[H _]]]; [left; exact H| right; left; exact H| right; right; exact H]. }
      assert (OS : a < As \/ As + 7176 <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (SEPS _ Hb) as Q; unfold apart in Q; lia| lia]. }
      assert (OL : a < lo \/ bv_unsigned sp <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (BLB _ Hb); lia| lia]. }
      destruct HWc as [-> |(-> & NEW)]; unfold ix_WF, ix_W; cbn [topX ix_L ix_lo ix_sp ix_rest0 il_S il_As il_Aw il_NO app outside ix_wb]; rewrite ?LR.
      - repeat split; lia.
      - destruct (BW NEW) as ((Q1 & _ & _ & Q4) & Q2 & _ & Q5). unfold iwsz in *.   (* [N4] *)
        assert (OWn : a < Awl \/ Awl + 2 ^ is_wbits s_a <= a).
        { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (Q5 _ Hb) as Q; unfold apart in Q; lia| lia]. }
        rewrite (wbX_win (HWBW NEW)). repeat split; lia. }
    exact (AG a Ra OUTW HC).
  Qed.

  Lemma top_pres : forall W m',
    munch W m m' -> wmono psegs m m' -> (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) ->
    lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF); (QO, QO + aout)] m m'.
  Proof.
    intros W m' MU WM HWc. apply (top_pres_core W m'); [|exact HWc].
    intros a Ra OUTW _. split; [apply MU; unfold wa; rewrite unsigned_lit by lia; exact OUTW| apply WM].
  Qed.

  Lemma top_env_gen : forall W mb m' (spb spx : word) (stx : PState) (errx : word),
    lx_env mb stx OW LB spb tp B lo errx canary ->
    munch W mb m' -> wmono psegs mb m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned spx) -> bv_unsigned spx <= bv_unsigned sp ->
    (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) ->
    lx_env m' stx OW LB spx tp B lo errx canary.
  Proof.
    intros W mb m' spb spx stx errx ENVx MU WM MI' STK' SPX HWc.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S il_NO ix_rest0] in X1, X4. rewrite LR in X4.
    pose proof ENVx as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & _).
    destruct SIF as (SF1 & SF2 & _). unfold ZS_SIZEOF in SF2. destruct INU as (bu & Hbu & EU1 & EU2).
    assert (WOK0 : Forall (rclient_write_ok (OW ++ LB)) (ix_W topX)).
    { unfold ix_W. cbn [topX ix_L ix_lo ix_sp ix_rest0 il_S il_As il_NO]. rewrite LR.
      constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]; unfold rclient_write_ok; cbn [fst snd].
      - left. lia.
      - left. lia.
      - right; right. exists (sp_, As, 7176). split; [apply in_or_app; left; unfold iblk_list; apply in_or_app; right; left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia.
      - right; right. exists bu. split; [apply in_or_app; right; exact Hbu|]. lia. }
    assert (OUT0 : forall a, B <= a \/ (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000 -> outside (ix_W topX) a).
    { intros a Ha. unfold ix_W. cbn [topX ix_L ix_lo ix_sp ix_rest0 il_S il_As il_NO outside]. rewrite LR.
      pose proof (BLB _ Hbu) as RU. pose proof (HBR _ _ _ bu (proj1 ENVx) (in_or_app _ _ _ (or_intror Hbu))) as (_ & _ & _ & _ & R5).
      repeat split; lia. }
    destruct SIF as (SF0 & _). eapply (lx_env_munch W mb m' stx OW LB spb spx tp B lo errx canary HFRAME ENVx MU WM MI' STK'); [pose proof ENV as E9; unfold lx_env in E9; destruct E9 as (_ & _ & _ & _ & _ & _ & SPB9 & _); lia| |].
    - destruct HWc as [-> |(-> & NEW)]; [exact WOK0|]. unfold ix_WF. apply Forall_app. split; [exact WOK0|]. constructor; [|constructor].
      destruct w as [wp|] eqn:EW; [|exfalso; apply NEW; reflexivity]. right; right. exists (wp, Awl, iwsz s_a). cbn [topX ix_L il_Aw fst snd blk_addr blk_size ix_wb].
      split; [apply in_or_app; left; left; reflexivity| unfold iwsz; rewrite (wbX_win (HWBW NEW)); lia].   (* [N4] the stream's window *)
    - intros a Ha. destruct HWc as [-> |(-> & NEW)]; [exact (OUT0 a Ha)|]. unfold ix_WF. apply outside_app || idtac.
      destruct (BW NEW) as ((Q1 & _ & _ & Q4) & Q2 & _). pose proof (OUT0 a Ha) as O0. unfold ix_W in *. cbn [topX ix_L ix_lo ix_sp ix_rest0 il_S il_As il_Aw il_NO app outside ix_wb] in *.
      unfold iwsz in *. try rewrite (wbX_win (HWBW NEW)) in *. repeat split; lia.   (* [N4] *)
  Qed.
  Lemma top_env : forall W m' (spx : word) (stx : PState) (errx : word),
    lx_env m stx OW LB sp tp B lo errx canary ->
    munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned spx) -> bv_unsigned spx <= bv_unsigned sp ->
    (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) ->
    lx_env m' stx OW LB spx tp B lo errx canary.
  Proof. intros W m' spx stx errx. apply top_env_gen. Qed.

  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_def.
  Hypothesis FRM0 : frm0 fc.

  Lemma top_noask_post : forall stop w' ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> PATG topX w' -> asked stop w' = false ->
    (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
    (exists W, (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) /\ IFIN W topX (fin_rc stop w') (fin_w stop w') ms') ->
    (i_wantsP fl) inp x aout w = false /\
    inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m None st ms'.
  Proof.
    intros stop w' ms' EL HW' HP' HASK HRST (W & HWc & HFIN).
    pose proof (top_model_noask stop w' (wans_g (gwb []) true) EL HW' (LINV_of_PATG _ _ HP') HASK) as EM.   (* [RG] ours' LINV, theirs' region step *)
    destruct (zi_stepP fl s_a x inp aout (gwb []) true HIREL HATY top_ZC) as (s_c' & EZI & HIREL' & HATY' & EWW). cbv zeta in EZI, HIREL', HATY', EWW.
    try change Z_NO_FLUSH with 0 in EZI, HIREL', HATY', EWW. rewrite EM in EZI, HIREL', HATY', EWW. cbn [fst snd] in EZI, HIREL', HATY', EWW.
    assert (EIW : (i_wantsP fl) inp x aout w = false).
    { unfold i_wantsP. rewrite EWW. reflexivity. }
    split; [exact EIW|].
    destruct (top_cfacts stop w' EL HW' (LINV_of_PATG _ _ HP') HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). cbv zeta in *.
    destruct (top_succ_noask stop w' HW' HP' HASK) as (HPQ' & HIFF' & HWBF).   (* [N4] HWBF *)
    assert (ECF : w_c (fin_w stop w') = fin_c stop w').
    { destruct stop; cbn [fin_w fin_c]; [|reflexivity]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    assert (ERF : w_r (fin_w stop w') = w_r w').
    { destruct stop; cbn [fin_w]; [|reflexivity]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    destruct (fin_w stop w') as [s_f c_f r_f] eqn:EFW. cbn [w_s w_c w_r] in *. subst c_f r_f.
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topX ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.   (* [RG] N4's 12 fields; region form otherwise *)
    destruct (top_data topX W s_f (fin_c stop w') (w_r w') m' w Awl s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4 ltac:(rewrite C8; destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _); cbn [topX ix_rest0] in Pout; rewrite Pout, (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    (* [N4] the post's window size: the post stream's wbits are the final state's (IREL), which are the call's *)
    (* [N4] under a window (w <> None) the stream's wbits are 8..15, so the call's (wbX_win); without one the block
       list names no window size (iblk_size_irrel) *)
    assert (EWF : w <> None -> iwsz s_f = iwsz s_a) by (intros NE; unfold iwsz; rewrite HWBF, (wbX_win (HWBW NE)); reflexivity).
    rewrite (iblk_size_irrel w Awl (iwsz s_f) (iwsz s_a) sp_ As EWF) in ZR'.
    assert (EWS : w <> None -> forall zs, i_wsz (mkIZ s_c' zs) = iwsz s_a).
    { intros NE zs. pose proof (IREL_wbits _ _ HIREL') as EI. unfold i_wsz, iwsz. cbn [iz_s] in EI |- *.
      rewrite EI, HWBF, (wbX_win (HWBW NE)). reflexivity. }
    unfold inflate_post. exists t0, t1, t2, (wz (fin_rc stop w')), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, Awl, (PI + ic_next_in (fin_c stop w')).   (* [RG] region form *)
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w'))) = ic_next_out (fin_c stop w')) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w')))) with (ZIface.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w')))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    change (if false then None else w) with w.
    rewrite (iblk_size_irrel w Awl (i_wsz (mkIZ s_c' _)) (iwsz s_a) sp_ As (fun NE => EWS NE _)).   (* [N4] *)
    split; [exact EMS|]. split.
    { unfold lx_post_env. split; [exists errv; exact (top_env W m' sp st errv ENV MU' WM' MI' STK' ltac:(lia) HWc)|]. split; [exact FRM0|].
      split; [|split; reflexivity].
      exact (top_pres W m' MU' WM' HWc). }
    split; [exact HWA|]. split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|].
    split; [exact PUB'|]. split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]. split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; exact ZR'| exact UARR'].
  Qed.

  (** [N4] the header window 0's PATG0: no window and no output, so the leave does not ask *)
  Lemma top_lvcond0 : forall w', PATG0 topX w' -> lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w') = false.
  Proof.
    intros [s c r] HP. destruct HP as (_ & _ & _ & _ & P5 & _ & _ & P8 & _). cbn [w_s w_c w_r] in *.
    unfold lv_S0, lv_C0. cbn [w_s w_c w_r]. rewrite lv_cond_v by lia.
    rewrite P8, P5, Z.sub_diag. reflexivity.
  Qed.
  Lemma asked0 : forall stop w', PATG0 topX w' -> asked stop w' = false.
  Proof. intros [|rc] w' HP; [unfold asked; rewrite (top_lvcond0 w' HP); reflexivity| reflexivity]. Qed.
  Lemma top_w0 : forall w', PATG0 topX w' -> w = None.
  Proof. intros w' (_ & _ & _ & _ & _ & _ & HH & _). cbn [topX ix_hasw] in HH. destruct w; [discriminate HH| reflexivity]. Qed.

  (** [N4] the header window 0: the stream after a call that ends at PATG0 (its header not yet read, or failed) *)
  Lemma top_succ_noask0 : forall stop w', WINV w' -> PATG0 topX w' ->
    PATIq (w_s (fin_w stop w')) /\ (w = None <-> is_window_blk (w_s (fin_w stop w')) = None).
  Proof.
    intros stop w' HW' HP0. pose proof (top_w0 w' HP0) as EWN.
    destruct (top_wfacts_gen w' HW' (or_intror (or_introl HP0))) as (_ & _ & _ & _ & _ & _ & _ & EWB & EMO & EWS & _).
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof HP0 as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _ & _ & _ & _ & [PL PHD] & (_ & POW & _) & PBK).   (* [U] bk_ok *)
    pose proof (lvw_back w') as F10.   (* [U] *)
    assert (HQ : forall s_f, is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') ->
                   is_flags s_f = is_flags (w_s w') -> is_mode s_f = is_mode (w_s w') -> is_last s_f = is_last (w_s w') ->
                   is_havedict s_f = is_havedict (w_s w') -> is_window_blk s_f = is_window_blk (w_s w') -> is_wsize s_f = is_wsize (w_s w') ->
                   is_window s_f = is_window (w_s w') -> is_back s_f = is_back (w_s w') ->   (* [U] *)
                   PATIq s_f /\ (w = None <-> is_window_blk s_f = None)).
    { intros s_f E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. rewrite EWN, E8, P6. split; [|split; intros _; reflexivity].
      (* [U] PATIq = (PATIq0 \/ PATIqh) /\ bk_ok; bk_ok from PATG0's, the back and the mode kept *)
      unfold PATIq. split; [|unfold bk_ok in PBK |- *; rewrite E11, E5; exact PBK].
      left; unfold PATIq0. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9, E10.   (* [N6] PATIq0 *)
      split; [right; exact P1|]. split. { right. split; [destruct P1 as [E|[E|E]]; lia|]. split; [exact P3|]. split; [exact P6|]. split; [exact P8|].   (* [N7] *)
                                   destruct P9 as [(M & W & _)|(M & W)]; [left; split; assumption| right; split; assumption]. }
      split; [exact P2|]. split. { right. split; [exact P3|]. destruct P9 as [(M & _)|(M & _)]; [left| right]; exact M. }
      split. { destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
      split; [exact PL|]. split; [exact PHD| exact POW]. }
    destruct stop as [|rc]; cbn [fin_w].
    2:{ apply HQ; reflexivity. }
    rewrite (top_lvcond0 w' HP0). cbn [w_s].
    apply HQ; assumption.
  Qed.

  Lemma top_noask_post0 : forall stop w' ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> PATG0 topX w' ->
    (match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end) ->
    (exists W, (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) /\ IFIN W topX (fin_rc stop w') (fin_w stop w') ms') ->
    (i_wantsP fl) inp x aout w = false /\   (* [RG] region form *)
    inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m None st ms'.
  Proof.
    intros stop w' ms' EL HW' HP0 HRST (W & HWc & HFIN).
    pose proof (asked0 stop w' HP0) as HASK. pose proof (top_w0 w' HP0) as EWN.
    pose proof (top_model_noask stop w' (wans_g (gwb []) true) EL HW' (or_intror (or_introl HP0)) HASK) as EM.
    destruct (zi_stepP fl s_a x inp aout (gwb []) true HIREL HATY top_ZC) as (s_c' & EZI & HIREL' & HATY' & EWW). cbv zeta in EZI, HIREL', HATY', EWW.
    try change Z_NO_FLUSH with 0 in EZI, HIREL', HATY', EWW. rewrite EM in EZI, HIREL', HATY', EWW. cbn [fst snd] in EZI, HIREL', HATY', EWW.
    assert (EIW : (i_wantsP fl) inp x aout w = false).
    { unfold i_wantsP. rewrite EWW. reflexivity. }
    split; [exact EIW|].
    destruct (top_cfacts stop w' EL HW' (or_intror (or_introl HP0)) HRST) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). cbv zeta in *.
    destruct (top_succ_noask0 stop w' HW' HP0) as (HPQ' & HIFF').
    assert (ECF : w_c (fin_w stop w') = fin_c stop w').
    { destruct stop; cbn [fin_w fin_c]; [|reflexivity]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    assert (ERF : w_r (fin_w stop w') = w_r w').
    { destruct stop; cbn [fin_w]; [|reflexivity]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    assert (POUT : arr_len (ic_outbuf (w_c w')) = Z.of_nat (length (ix_rest0 topX))).
    { destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pout & _). exact Pout. }
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    destruct (fin_w stop w') as [s_f c_f r_f] eqn:EFW. cbn [w_s w_c w_r] in *. subst c_f r_f.
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topX ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    (* [RG] region form: the room's bytes come from top_data (no transport of the room's outer parts) *)
    destruct (top_data topX W s_f (fin_c stop w') (w_r w') m' w Awl s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4
                ltac:(rewrite C8, POUT; cbn [topX ix_rest0]; rewrite (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    unfold inflate_post. exists t0, t1, t2, (wz (fin_rc stop w')), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, Awl, (PI + ic_next_in (fin_c stop w')).
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w'))) = ic_next_out (fin_c stop w')) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w')))) with (ZIface.zlength (arr_slice (ic_outbuf (fin_c stop w')) 0 (ic_next_out (fin_c stop w')))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    (* no window: the block lists are the stream state's alone, at any window size *)
    pose proof (top_env W m' sp st errv ENV MU' WM' MI' STK' ltac:(lia) HWc) as ENV'.
    rewrite EWN in ENV', ZR' |- *.
    split; [exact EMS|]. split.
    { unfold lx_post_env. split; [exists errv; exact ENV'|]. split; [exact FRM0|].
      split; [|split; reflexivity].
      exact (top_pres W m' MU' WM' HWc). }
    split; [intros NE; exfalso; apply NE; reflexivity|]. split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|].
    split; [exact PUB'|]. split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]. split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; exact ZR'| exact UARR'].   (* [RG] region form *)
  Qed.


  (** [N6] a gzip header (PATGz) at the leave: no output in the call, so the leave asks for no window; the stream's
      post state is PATIq's header disjunct (PATIqh) *)
  Lemma top_hasw_iff_z : forall w', PATGz topX w' -> (w = None <-> is_window_blk (w_s w') = None).
  Proof.
    intros w' (_ & _ & _ & _ & _ & _ & _ & _ & Pwin & _ & _ & _ & _ & _ & (_ & _ & _ & _ & PHW) & _). cbn [topX ix_hasw] in Pwin, PHW. split.
    - intros E. destruct (is_window_blk (w_s w')) eqn:EB; [|reflexivity]. exfalso. specialize (Pwin ltac:(discriminate)). rewrite E in Pwin. discriminate Pwin.
    - intros E. destruct w as [wp|] eqn:EW; [|reflexivity]. exfalso. exact (PHW eq_refl E).
  Qed.

  Lemma asked_z : forall stop w', WINV w' -> PATGz topX w' -> asked stop w' = false.
  Proof.
    intros [|rc] w' HW HP; [|reflexivity]. unfold asked.
    destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')) eqn:EC; [|reflexivity]. cbn [andb].
    destruct w' as [s c r]. pose proof HP as (_ & _ & _ & _ & _ & _ & _ & P8 & _). cbn [w_s w_c w_r] in *.
    unfold lv_S0, lv_C0 in EC. cbn [w_s w_c w_r] in EC. rewrite lv_cond_v in EC by lia.
    unfold lv_condv in EC. rewrite P8, Z.sub_diag in EC. cbn [Z.eqb negb andb] in EC.
    destruct (Z.eqb_spec (is_wsize s) 0) as [W0|W0]; [cbn [negb orb] in EC; discriminate EC|].
    pose proof HW as (HCORE & _). destruct HCORE as (C1 & _). cbn [w_s] in C1.
    destruct (lvw_fields (mkW s c r)) as (_ & _ & _ & _ & _ & _ & _ & _ & F9). cbv zeta in F9.
    assert (NB : is_window_blk s <> None) by (intros E; exact (W0 (C1 E))).
    unfold no_window. rewrite F9. cbn [w_s]. destruct (is_window_blk s); [reflexivity| exfalso; apply NB; reflexivity].
  Qed.

  Lemma PATIq_of_PATGz : forall X s c r s_f, PATGz X (mkW s c r) -> 8 <= ix_wb X <= 15 ->
    is_wrap s_f = is_wrap s -> is_wbits s_f = is_wbits s -> is_head s_f = is_head s -> is_flags s_f = is_flags s ->
    is_mode s_f = is_mode s -> is_check s_f = is_check s -> is_bits s_f = ir_bits r ->
    is_last s_f = is_last s -> is_havedict s_f = is_havedict s ->
    (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
    is_back s_f = is_back s ->   (* [U] *)
    PATIq s_f.
  Proof.
    intros X s c r s_f (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _ & _ & _ & _ & [PL PHD] & _ & PFB & PBK) XWB E1 E2 E3 E4 E5 E6 E7 E8 E9 HB EBK.
    cbn [w_s w_c w_r] in *.
    (* [U] PATIq = (PATIq0 \/ PATIqh) /\ bk_ok *)
    unfold PATIq. split; [|unfold bk_ok in PBK |- *; rewrite EBK, E5; exact PBK].
    right. unfold PATIqh. rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9.
    split; [exact P1|]. split; [rewrite P2; exact XWB|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5|]. split; [exact P6|].
    split; [exact PFB|]. split; [exact PL|]. split; [exact PHD| exact HB].
  Qed.

  (** the leave with no output keeps the check, and saves the register bits *)
  Lemma lvw_cb0 : forall s c r, ir_out r = ir_left r ->
    is_check (w_s (lv_w (mkW s c r))) = is_check s /\ is_bits (w_s (lv_w (mkW s c r))) = ir_bits r.
  Proof.
    intros s c r E. unfold lv_w. cbn [w_s w_c w_r]. rewrite lv_pre_shape. cbv zeta. cbn [fst].
    assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = 0).
    { unfold c_rest. cbn [ic_avail_out icset_avail_in icset_next_in icset_avail_out icset_next_out]. rewrite E, Z.sub_diag. reflexivity. }
    rewrite EO. cbn [Z.eqb negb]. rewrite Bool.andb_false_r. unfold s_rest. cbn [is_check is_bits iset_total iset_bits iset_hold]. split; reflexivity.
  Qed.

  Lemma top_succ_noaskz : forall w', WINV w' -> PATGz topX w' ->
    PATIq (w_s (fin_w SLeave w')) /\ (w = None <-> is_window_blk (w_s (fin_w SLeave w')) = None)
    /\ is_wbits (w_s (fin_w SLeave w')) = wbX.
  Proof.
    intros w' HW' HP'. pose proof (top_hasw_iff_z w' HP') as HIFF.
    pose proof HP' as (_ & PW & _ & _ & _ & _ & _ & P8 & _ & _ & _ & _ & _ & _ & (POB & POW & _) & _). cbn [topX ix_wb] in PW.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    destruct w' as [s' c' r']. cbn [w_s w_c w_r] in *.
    destruct (lvw_cb0 s' c' r' P8) as (FC & FB).
    assert (HIFF1 : w = None <-> is_window_blk (w_s (lv_w (mkW s' c' r'))) = None) by (rewrite F9; exact HIFF).
    cbn [fin_w].
    lazymatch goal with |- context [if lv_cond ?a ?b ?c ?d then _ else _] => destruct (lv_cond a b c d) eqn:EC end; cbn [w_s].
    2:{ split; [|split; [exact HIFF1| rewrite F2; exact PW]].
        apply (PATIq_of_PATGz topX s' c' r' _ HP' wbX_range F1 F2 F3 F4 F5 FC FB F6 F7); [rewrite F8; exact POW| exact (lvw_back (mkW s' c' r'))]. }
    destruct (top_wfacts_z _ HW' HP') as ((Hwb & Hws & Hwn & Hwh & _) & _ & _ & RO & ROP & _).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zg_inflate_glue.updw_core_facts
      (w_s (lv_w (mkW s' c' r'))) (ic_outbuf c') (ir_put r') (lv_o (mkW s' c' r')) Hwb Hws Hwn Hwh ltac:(lia)
                ltac:(rewrite F8; exact POW) ltac:(intros j Hj; apply POB; unfold lv_o in *; cbn [w_r] in *; lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    destruct (updw_core_cb (w_s (lv_w (mkW s' c' r'))) (ic_outbuf c') (ir_put r') (lv_o (mkW s' c' r'))) as (GC & GB).
    split; [| split; [rewrite G9; exact HIFF1| rewrite G2, F2; exact PW]].
    apply (PATIq_of_PATGz topX s' c' r' _ HP' wbX_range); [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4
       | rewrite G5; exact F5| rewrite GC; exact FC| rewrite GB; exact FB| rewrite G6; exact F6| rewrite G7; exact F7| exact G8| rewrite updw_core_back; exact (lvw_back (mkW s' c' r'))].
  Qed.
  (** [N6] the post of a call that leaves inside a gzip header (PATGz): top_noask_post's walk at SLeave *)
  Lemma top_noask_postz : forall w' ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATGz topX w' ->
    (exists W, (W = ix_W topX \/ (W = ix_WF topX /\ w <> None)) /\ IFIN W topX (fin_rc SLeave w') (fin_w SLeave w') ms') ->
    (i_wantsP fl) inp x aout w = false /\   (* [RG] region form *)
    inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m None st ms'.
  Proof.
    intros w' ms' EL HW' HP' (W & HWc & HFIN).
    pose proof (asked_z SLeave w' HW' HP') as HASK.
    pose proof (top_model_noask SLeave w' (wans_g (gwb []) true) EL HW' (or_intror (or_intror HP')) HASK) as EM.
    destruct (zi_stepP fl s_a x inp aout (gwb []) true HIREL HATY top_ZC) as (s_c' & EZI & HIREL' & HATY' & EWW). cbv zeta in EZI, HIREL', HATY', EWW.
    try change Z_NO_FLUSH with 0 in EZI, HIREL', HATY', EWW. rewrite EM in EZI, HIREL', HATY', EWW. cbn [fst snd] in EZI, HIREL', HATY', EWW.
    assert (EIW : (i_wantsP fl) inp x aout w = false).
    { unfold i_wantsP. rewrite EWW. reflexivity. }
    split; [exact EIW|].
    destruct (top_cfacts SLeave w' EL HW' (or_intror (or_intror HP')) I) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). cbv zeta in *.
    destruct (top_succ_noaskz w' HW' HP') as (HPQ' & HIFF' & HWBF).   (* [N4] HWBF *)
    assert (ECF : w_c (fin_w SLeave w') = fin_c SLeave w').
    { cbn [fin_w fin_c]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    assert (ERF : w_r (fin_w SLeave w') = w_r w').
    { cbn [fin_w]. destruct (lv_cond fl (lv_S0 w') (lv_C0 w') (w_r w')); reflexivity. }
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    destruct (fin_w SLeave w') as [s_f c_f r_f] eqn:EFW. cbn [w_s w_c w_r] in *. subst c_f r_f.
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topX ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    (* [RG] region form: the room's bytes come from top_data (no transport of the room's outer parts) *)
    destruct (top_data topX W s_f (fin_c SLeave w') (w_r w') m' w Awl s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4 ltac:(rewrite C8; destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pout & _); cbn [topX ix_rest0] in Pout; rewrite Pout, (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    (* [N4] the post's window size: the post stream's wbits are the final state's (IREL), which are the call's *)
    (* [N4] under a window (w <> None) the stream's wbits are 8..15, so the call's (wbX_win); without one the block
       list names no window size (iblk_size_irrel) *)
    assert (EWF : w <> None -> iwsz s_f = iwsz s_a) by (intros NE; unfold iwsz; rewrite HWBF, (wbX_win (HWBW NE)); reflexivity).
    rewrite (iblk_size_irrel w Awl (iwsz s_f) (iwsz s_a) sp_ As EWF) in ZR'.
    assert (EWS : w <> None -> forall zs, i_wsz (mkIZ s_c' zs) = iwsz s_a).
    { intros NE zs. pose proof (IREL_wbits _ _ HIREL') as EI. unfold i_wsz, iwsz. cbn [iz_s] in EI |- *.
      rewrite EI, HWBF, (wbX_win (HWBW NE)). reflexivity. }
    unfold inflate_post. exists t0, t1, t2, (wz (fin_rc SLeave w')), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, Awl, (PI + ic_next_in (fin_c SLeave w')).   (* [RG] region form *)
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (fin_c SLeave w')) 0 (ic_next_out (fin_c SLeave w'))) = ic_next_out (fin_c SLeave w')) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (fin_c SLeave w')) 0 (ic_next_out (fin_c SLeave w')))) with (ZIface.zlength (arr_slice (ic_outbuf (fin_c SLeave w')) 0 (ic_next_out (fin_c SLeave w')))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    change (if false then None else w) with w.
    rewrite (iblk_size_irrel w Awl (i_wsz (mkIZ s_c' _)) (iwsz s_a) sp_ As (fun NE => EWS NE _)).   (* [N4] *)
    split; [exact EMS|]. split.
    { unfold lx_post_env. split; [exists errv; exact (top_env W m' sp st errv ENV MU' WM' MI' STK' ltac:(lia) HWc)|]. split; [exact FRM0|].
      split; [|split; reflexivity].
      exact (top_pres W m' MU' WM' HWc). }
    split; [exact HWA|]. split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|].
    split; [exact PUB'|]. split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]. split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; exact ZR'| exact UARR'].   (* [RG] region form *)
  Qed.
  Lemma top_model_ask : forall w' ans,
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    inflate_p ans s_a zc fl
    = (match ans with
       | None => (iset_mode (w_s (lv_w w')) MEM, zret_of_icall (w_c (lv_w w')) Z_MEM_ERROR)
       | Some (b, g) => (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (Some b)) (iarr_u8_of g 0 (iwsz (w_s (lv_w w'))))) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w'),
                         zret_of_icall (w_c (lv_w w')) (fin_rc SLeave w'))
       end, true).   (* [N4] the fresh window at the state's size (was 32768), s_fresh's form *)
  Proof.
    intros w' ans EL HW' HP' HASK.
    rewrite (inflate_p_shape ans s_a zc fl (RefInflateSafeS2.INV_check _ top_INV)), EL.
    destruct (top_wfacts w' HW' HP') as ((Hwb & _) & _ & _ & RO & _).
    destruct (c_rest_proj (w_c w') (w_r w')) as (Q1 & Q2 & Q3 & Q4).
    unfold leave_res. cbv zeta. unfold asked, lv_S0, lv_C0 in HASK. rewrite Q1, Q2, Q3, Q4. cbn [fin_rc].
    unfold lv_o in *. rewrite !(wrap32_id (ir_out (w_r w') - ir_left (w_r w'))) by lia.
    apply andb_prop in HASK. destruct HASK as [EC ENW]. rewrite EC.
    unfold lv_w in *. cbn [w_s w_c] in *. unfold uw_pure, lv_mem. rewrite ENW. unfold no_window in ENW.
    destruct (is_window_blk (fst (lv_pre (s_rest (w_s w') (w_r w')) (c_rest (w_c w') (w_r w')) (w_r w')))) as [b|]; [discriminate ENW|].
    rewrite shl32_1_pow by lia. unfold iwsz.   (* [N4] was: rewrite Hwb. change (shl32 1 15) with 32768. *)
    destruct ans as [[b g]|]; reflexivity.
  Qed.

  Lemma top_iw : forall stop w', inf_loop ivar_ref fl (W0 s_a zc) = (stop, w') -> WINV w' -> LINV topX w' ->   (* [N4] LINV *)
    (i_wantsP fl) inp x aout w = asked stop w'.   (* [RG] region form *)
  Proof.
    intros stop w' EL HW' HPL.
    destruct (zi_stepP fl s_a x inp aout (gwb []) true HIREL HATY top_ZC) as (_ & _ & _ & _ & EWW). cbv zeta in EWW. try change Z_NO_FLUSH with 0 in EWW.
    unfold i_wantsP. rewrite EWW.
    destruct (asked stop w') eqn:EA.
    - destruct stop as [|rc]; [|discriminate EA].
      destruct HPL as [HP'|[HP0|HPz]]; [| exfalso; rewrite (asked0 SLeave w' HP0) in EA; discriminate EA
                                       | exfalso; rewrite (asked_z SLeave w' HW' HPz) in EA; discriminate EA].   (* [N6] *)
      rewrite (top_model_ask w' _ EL HW' HP' EA). cbn [snd andb].
      unfold asked in EA. apply andb_prop in EA. destruct EA as [_ ENW]. unfold no_window in ENW.
      destruct (lvw_fields w') as (_ & _ & _ & _ & _ & _ & _ & _ & F9). cbv zeta in F9.
      assert (EB : is_window_blk (w_s (lv_w w')) = None) by (destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]).
      rewrite EB in F9. rewrite (proj2 (top_hasw_iff w' HP') (eq_sym F9)). reflexivity.
    - rewrite (top_model_noask stop w' _ EL HW' HPL EA). reflexivity.
  Qed.


  (* [N4] the zcalloc / malloc route (dead on a harness stream; W5R keeps it) is not carried to W5N:
  Lemma top_ask_malloc : forall w' ms1 (Q : option bptr -> PState -> machine_state -> Prop),
    ILVM (ix_W topX) topX (lv_w w') PC_MALLOC (wz 32768) (fun _ => True) ms1 ->
    (forall x21 x22 x23 x26 x27 m1 r st' ms2,
        rw_cells psegs m1 (bv_unsigned sp + -320)
          [CB 8 fj; C8 x21; C8 x20; C8 (wz (ir_out (w_r w') - ir_left (w_r w'))); C8 x18c; C8 (wz (QO + ir_put (w_r w')));
       C8 (wz S); C8 (wz PC_LV_BACK)] ->
        iframeL topX (w_r w') m1 -> IREP m1 L (w_s (lv_w w')) (w_c (lv_w w')) -> iin m1 topX -> iout m1 L rest0 (w_c (lv_w w')) (ir_put (w_r w')) ->
        munch (ix_W topX) m m1 -> wmono psegs m m1 ->
        lx_env m1 st OW LB (wz (bv_unsigned sp + -320)) tp B lo errv canary ->
        rmalloc_post (wz PC_UW_RET) (wz (bv_unsigned sp + -320)) gp tp (wz (QO + ir_put (w_r w'))) (wz (ir_out (w_r w') - ir_left (w_r w')))
                     (wz 1) (wz As) (wz (ir_in (w_r w'))) x21 x22 x23 (wz (ir_out (w_r w'))) (wz As) x26 x27 F fc st (OW ++ LB) 32768 lo B m1 r st' ms2 ->
        evt psegs (Q r st') ms2) ->
    implM psegs (raw_malloc 32768) st Q ms1.
  Proof.
    intros w' ms1 Q HM K.
    destruct HM as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x21 & x22 & x23 & x26 & x27 & t3 & t4 & t5 & t6 & m1 & -> & FRU & FRI & STK1 & HREP1 & IN1 & OUT1 & MI1 & MU1 & WM1 & _).
    cbn [topX ix_sp ix_gp ix_tp ix_L ix_lo ix_F ix_fc ix_m0 ix_rest0 il_NO il_As lv_w w_r w_s w_c] in *. fold topX in *.
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    assert (E320 : bv_unsigned (wz (bv_unsigned sp + -320)) = bv_unsigned sp + -320) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 st OW LB (wz (bv_unsigned sp + -320)) tp B lo errv canary).
    { apply (top_env (ix_W topX) m1 (wz (bv_unsigned sp + -320)) st errv ENV MU1 WM1 MI1); [rewrite E320; exact STK1| rewrite E320; lia| left; reflexivity]. }
    pose proof ENV1 as E1. unfold lx_env in E1. destruct E1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & _ & ST1 & LOC1 & _ & ERR1 & TP1 & _).
    eapply implM_post_evt''.
    { eapply (MALLOC (wz PC_UW_RET) (wz (bv_unsigned sp + -320)) gp tp t0 t1 t2 _ _ (wz 32768) a1 a2 a3 a4 a5 a6 a7 _ _ _ _ _ _ _ _ _ _ t3 t4 t5 t6 F fc m1 st (OW ++ LB) 32768 lo B errv);
        [exact HP1| exact AUX1| exact SPB1| exact ST1| exact LOC1| rewrite E320; unfold Z_INFLATE_STACK in LOSP; lia| exact ERR1| exact MI1| exact TP1| reflexivity| lia]. }
    intros r st' ms2 PO. eapply (K x21 x22 x23 x26 x27 m1 r st' ms2); try eassumption.
  Qed.
  end of the [N4] edit *)

  Lemma top_ask_rebase : forall w' m1 m2 (fj : list byte) (x18c x20 x21 : word),   (* [U] the U frame cells *)
    WINV w' -> PATG topX w' -> is_window_blk (w_s (lv_w w')) = None ->
    rheap_pres (OW ++ LB) (bv_unsigned sp + -320) m1 m2 ->
    rw_cells psegs m1 (bv_unsigned sp + -320)   (* [14] the 1.4 updatewindow saves, as W5W Z_infl_leave2's ILVM *)
      [CB 8 fj; C8 x20; C8 (wz (ir_out (w_r w') - ir_left (w_r w'))); C8 x18c; C8 (wz S); C8 (wz (QO + ir_put (w_r w')));
       C8 (wz As); C8 (wz PC_LV_BACK)] ->
    iframeL topX (w_r w') m1 -> IREP m1 L (w_s (lv_w w')) (w_c (lv_w w')) -> iin m1 topX -> iout m1 L rest0 (w_c (lv_w w')) (ir_put (w_r w')) ->
    rw_cells psegs m2 (bv_unsigned sp + -320)   (* [14] *)
      [CB 8 fj; C8 x20; C8 (wz (ir_out (w_r w') - ir_left (w_r w'))); C8 x18c; C8 (wz S); C8 (wz (QO + ir_put (w_r w')));
       C8 (wz As); C8 (wz PC_LV_BACK)]
    /\ iframeL topX (w_r w') m2 /\ IREP m2 L (w_s (lv_w w')) (w_c (lv_w w')) /\ iin m2 topX /\ iout m2 L rest0 (w_c (lv_w w')) (ir_put (w_r w')).
  Proof.
    intros w' m1 m2 fj x18c x20 x21 HW' HP' EB HPR FRU FRI HREP IN1 OUT1.
    destruct (top_wfacts w' HW' HP') as (_ & _ & _ & _ & _ & RP & _).
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof top_ix_ok as XO. destruct XO as [X1 X2 X3 X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp ix_input ix_rest0 il_S il_As il_NI il_NO] in X1, X2, X3, X4.   (* [RG] N4's 12 fields *)
    destruct INU as (bu & Hbu & EU1 & EU2). pose proof (BLB _ Hbu) as RU.
    assert (RLO : lo < 2^63). { destruct SIF as (SF1 & SF2 & _). pose proof ENV as E9. unfold lx_env in E9. destruct E9 as (_ & _ & _ & _ & _ & _ & SPB9 & B63 & _). unfold Z_INFLATE_STACK, RMALLOC_STACK in *. lia. }
    split.
    - eapply W5U.U.Z_dview.rw_cells_agree; [exact FRU|]. apply (agree_iv (OW ++ LB) (bv_unsigned sp + -320)); [exact HPR| lia| cbn [cells_size csize Nat.add]; lia|].
      intros a Ha. left. lia.
    - destruct INC as [(EP0 & EA0)|(bc & Hbc & EC1 & EC2)].
      + eapply (imem_heap_pres0 topX _ _ (w_r w') (ir_put (w_r w')) (OW ++ LB) (bv_unsigned sp + -320) m1 m2 (sp_, As, 7176) bu HPR);
          cbn [topX ix_L ix_lo ix_sp ix_input ix_rest0 il_S il_As il_NI il_NO blk_addr blk_size fst snd]; rewrite ?LI, ?LR;
          try eassumption; try lia.
        * apply in_or_app. left. unfold iblk_list. apply in_or_app. right. left. reflexivity.
        * apply in_or_app. right. exact Hbu.
      + pose proof (BLB _ Hbc) as RC.
        eapply (imem_heap_pres topX _ _ (w_r w') (ir_put (w_r w')) (OW ++ LB) (bv_unsigned sp + -320) m1 m2 (sp_, As, 7176) bc bu HPR);
          cbn [topX ix_L ix_lo ix_sp ix_input ix_rest0 il_S il_As il_NI il_NO blk_addr blk_size fst snd]; rewrite ?LI, ?LR;
          try eassumption; try lia.
        * apply in_or_app. left. unfold iblk_list. apply in_or_app. right. left. reflexivity.
        * apply in_or_app. right. exact Hbc.
        * apply in_or_app. right. exact Hbu.
  Qed.

  (* [N4] the zcalloc / malloc route (dead on a harness stream; W5R keeps it) is not carried to W5N:
  Definition topXm (mb : mem) : ictx :=
    mkIX L fl lo (arr_of_list (zc_input zc)) rest0 hasw mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc.
  Lemma topXm_ok : forall mb, ix_ok (topXm mb).
  Proof. intros mb. destruct top_ix_ok as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11]. constructor; assumption. Qed.

  Lemma top_ask_null_evt : forall w' m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 x22 x23 x26 x27 t3 t4 t5 t6,
    WINV w' -> PATG topX w' -> is_window_blk (w_s (lv_w w')) = None ->
    rw_cells psegs m2 (bv_unsigned sp + -320)
      [CB 8 fj; C8 x21; C8 x20; C8 (wz (ir_out (w_r w') - ir_left (w_r w'))); C8 x18c; C8 (wz (QO + ir_put (w_r w')));
       C8 (wz S); C8 (wz PC_LV_BACK)] ->
    iframeL topX (w_r w') m2 -> IREP m2 L (w_s (lv_w w')) (w_c (lv_w w')) -> iin m2 topX -> iout m2 L rest0 (w_c (lv_w w')) (ir_put (w_r w')) ->
    mem_inv psegs m2 -> stk psegs m2 lo (bv_unsigned sp + -320) ->
    evt psegs (IFIN (ix_W (topXm m2)) (topXm m2) Z_MEM_ERROR (mkW (iset_mode (w_s (lv_w w')) MEM) (w_c (lv_w w')) (w_r w')))
      (MS (mkR (wz PC_UW_RET) (wz (bv_unsigned sp + -320)) gp tp t0 t1 t2 (wz (QO + ir_put (w_r w'))) (wz (ir_out (w_r w') - ir_left (w_r w'))) (wz 0)
               a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz As) (wz (ir_in (w_r w'))) x21 x22 x23 (wz (ir_out (w_r w'))) (wz As) x26 x27 t3 t4 t5 t6)
          F (wz PC_UW_RET) fc None m2 (seg_rom psegs)).
  Proof.
    intros w' m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 x22 x23 x26 x27 t3 t4 t5 t6 HW' HP' EB FRU FRI HREP IN2 OUT2 MI2 STK2.
    destruct (top_wfacts w' HW' HP') as (_ & _ & _ & _ & _ & RP & _). destruct top_lens as (_ & LR).
    eapply (leave_from_malloc_null (topXm m2) (lv_w w') (fun _ => True)); [| exact (topXm_ok m2)| exact EB| cbn [lv_w w_r topXm ix_rest0]; rewrite LR; lia].
    unfold ILVM. cbn [lv_w w_r w_s w_c topXm ix_sp ix_gp ix_tp ix_L ix_lo ix_F ix_fc ix_m0 ix_rest0 il_NO il_As].
    do 20 eexists. split; [reflexivity|]. split; [exact FRU|]. split; [exact FRI|]. split; [exact STK2|]. split; [exact HREP|].
    split; [exact IN2|]. split; [exact OUT2|]. split; [exact MI2|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact I].
  Qed.

  Lemma top_ask_null_post : forall w' m1 m2 st' errv2 ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    munch (ix_W topX) m m1 -> wmono psegs m m1 -> rheap_pres (OW ++ LB) (bv_unsigned sp + -320) m1 m2 ->
    lx_env m2 st' OW LB (wz (bv_unsigned sp + -320)) tp B lo errv2 canary -> ps_so st' = ps_so st -> ps_fa st' = ps_fa st ->
    IFIN (ix_W (topXm m2)) (topXm m2) Z_MEM_ERROR (mkW (iset_mode (w_s (lv_w w')) MEM) (w_c (lv_w w')) (w_r w')) ms' ->
    inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m None st' ms'.
  Proof.
    intros w' m1 m2 st' errv2 ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA HFIN.
    pose proof (top_model_ask w' None EL HW' HP' EA) as EM.
    destruct (zi_stepP fl s_a x inp aout (gwb []) false HIREL HATY top_ZC) as (s_c' & EZI & HIREL' & HATY' & _). cbv zeta in EZI, HIREL', HATY'.
    try change Z_NO_FLUSH with 0 in EZI, HIREL', HATY'. change (wans_g (gwb []) false) with (@None (ZProg.blk * (Z -> Z))) in EZI, HIREL', HATY'.
    rewrite EM in EZI, HIREL', HATY'. cbn [fst snd] in EZI, HIREL', HATY'.
    pose proof (top_iw SLeave w' EL HW' HP') as EIW. rewrite EA in EIW.
    destruct (top_cfacts SLeave w' EL HW' HP' I) as (C1 & C2 & C3 & C4 & C5 & C6 & _ & C8 & _). cbv zeta in *. cbn [fin_c] in *.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof (top_hasw_iff w' HP') as HIFF.
    assert (EB : is_window_blk (w_s (lv_w w')) = None).
    { unfold asked in EA. apply andb_prop in EA. destruct EA as [_ ENW]. unfold no_window in ENW. destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]. }
    assert (EWN : w = None) by (apply (proj2 HIFF); rewrite <- F9; exact EB).
    assert (Pf0 : is_flags (w_s w') = 0).
    { destruct (top_wfacts w' HW' HP') as (_ & _ & _ & RO & _).
      unfold asked in EA. apply andb_prop in EA. destruct EA as [EC _]. unfold lv_S0, lv_C0 in EC. rewrite lv_cond_v in EC by (unfold lv_o in RO; lia).
      destruct HW' as (HCORE & _). destruct HCORE as (CW1 & _). rewrite F9 in EB. rewrite (CW1 EB) in EC. unfold lv_condv in EC. cbn [Z.eqb negb orb] in EC.
      apply andb_prop in EC. destruct EC as [EC _]. apply andb_prop in EC. destruct EC as [EC _]. apply negb_true_iff in EC. apply Z.eqb_neq in EC.
      destruct HP' as (_ & _ & _ & Pfl & _). destruct Pfl as [Pf|(_ & _ & _ & Pf)]; [exact Pf| exfalso; lia]. }
    assert (HPQ' : PATIq (iset_mode (w_s (lv_w w')) MEM)).
    { destruct w' as [s' c' r']. pose proof HP' as HP0. pose proof HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & POW & _) & _). cbn [w_s w_c w_r] in *.
      eapply (PATIq_of_PATG topX s' c' r' _ HP0); cbn [is_wrap is_wbits is_head is_flags is_mode is_last is_havedict is_window iset_mode]; try assumption.
      - right. split; [reflexivity| exact Pf0].
      - rewrite F8. exact POW.
      - intros GZ. exfalso. destruct GZ as (G1 & _). lia. }   (* [N6] a zlib stream (flags 0) is no gzip one *)
    assert (HIFF' : w = None <-> is_window_blk (iset_mode (w_s (lv_w w')) MEM) = None) by (cbn [is_window_blk iset_mode]; rewrite F9; exact HIFF).
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topXm ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    destruct (top_data (topXm m2) (ix_W (topXm m2)) _ (w_c (lv_w w')) (w_r w') m' w Awl s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4 ltac:(rewrite C8; destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _); cbn [topX ix_rest0] in Pout; rewrite Pout, (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    unfold inflate_post. exists t0, t1, t2, (wz Z_MEM_ERROR), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, Awl, (PI + ic_next_in (w_c (lv_w w'))).
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w')))) = ic_next_out (w_c (lv_w w'))) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))) with (ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    change (Zlib_iface.iblocks None Awl sp_ As) with (iblk_list None Awl sp_ As).
    assert (EUNS : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a) by (intros a Ha; unfold wa; apply unsigned_lit; lia).
    split; [exact EMS|]. split.
    { unfold lx_post_env. split.
      { exists errv2. rewrite <- EWN. exact (top_env_gen (ix_W topX) m2 m' (wz (bv_unsigned sp + -320)) sp st' errv2 ENV2 MU' WM' MI' STK' ltac:(lia) (or_introl eq_refl)). }
      split; [exact FRM0|]. split; [|split; assumption].
      apply (top_pres_core (ix_W topX) m'); [| left; reflexivity].
      intros a Ra OUTW HC.
      assert (CL : rclient_addr (OW ++ LB) (bv_unsigned sp + -320) a).
      { destruct HC as [H|[(b & Hb & Hr)|H]]; [left; lia| right; right; exists b; split; [apply in_or_app; right; exact Hb| exact Hr]| right; left; exact H]. }
      destruct (HPR a Ra CL) as [E2 W2]. split.
      + rewrite (MU' (wa a)) by (rewrite EUNS by lia; exact OUTW). rewrite E2. apply MU1. rewrite EUNS by lia. exact OUTW.
      + intros H. apply WM'. apply W2. apply WM1. exact H. }
    split; [exact HWA|]. split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|].
    split; [exact PUB'|]. split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]. split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; rewrite EWN in ZR'; exact ZR'| exact UARR'].
  Qed.
  end of the [N4] edit *)

  (* [N4] the granted window's size: 2 ^ the call's window bits *)
  Notation WX := (2 ^ wbX) (only parsing).

  Definition topX2 (A : Z) (mb : mem) : ictx :=
    mkIX (il_setw L A) fl lo (arr_of_list (zc_input zc)) rest0 true mb sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
         wbX.   (* [N4] *)

  (* [N4] the granted window block is iwsz s_a bytes (was 32768) through topX2_ok / top_pres_blk / top_env_blk *)
  Lemma top_newblk : forall (p : bptr) A st' m2,
    rblock_range A (WX) -> RHEAP st' ((p, A, WX) :: OW ++ LB) m2 ->
    blk_ok A (WX) /\ A + WX <= lo /\ apart As 7176 A (WX) /\ (forall b, In b LB -> apart A (WX) (blk_addr b) (blk_size b)).
  Proof.
    intros p A st' m2 (R1 & R2 & R3 & R4 & R5) HP2.
    pose proof (pow_wb_range wbX wbX_range) as HWR.
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
    pose proof alloc_ceiling_range as CR.
    assert (INS : In (sp_, As, 7176) (OW ++ LB)) by (apply in_or_app; left; unfold iblk_list; apply in_or_app; right; left; reflexivity).
    assert (SEPA : forall b, In b (OW ++ LB) -> apart A (WX) (blk_addr b) (blk_size b)).
    { intros b Hb. pose proof (heap_sep st' [(p, A, WX)] (OW ++ LB) m2 (p, A, WX) b HND HBD HP2 (or_introl eq_refl) Hb) as X.
      cbn [blk_addr blk_size fst snd] in X. unfold apart. exact X. }
    split; [unfold blk_ok; repeat split; try assumption; lia|]. split; [lia|]. split.
    - pose proof (SEPA _ INS) as X. cbn [blk_addr blk_size fst snd] in X. unfold apart in *. lia.
    - intros b Hb. apply SEPA. apply in_or_app. right. exact Hb.
  Qed.

  Lemma topX2_ok : forall A mb, blk_ok A (WX) -> A + WX <= lo -> apart As 7176 A (WX) ->
    (forall b, In b LB -> apart A (WX) (blk_addr b) (blk_size b)) -> ix_ok (topX2 A mb).
  Proof.
    intros A mb (BA1 & _) BAlo SEPS SEPB.
    destruct top_ix_ok as [H1 H2 H3 H4 H5 H6 H7 _ _ _ _ _]. destruct top_lens as (LI & LR).
    destruct top_blocks as (_ & _ & _ & _ & BLB).
    destruct INU as (bu & Hbu & EU1 & EU2). pose proof (SEPB _ Hbu) as SU.
    destruct INC as [(EP0 & EA0)|(bc & Hbc & EC1 & EC2)].   (* [RG] theirs' NULL case, with N4's window bits *)
    { constructor; try assumption; try exact wbX_range;
        cbn [topX2 ix_hasw ix_L ix_lo ix_input ix_rest0 il_setw il_S il_As il_Aw il_NI il_NO ix_wb]; intros _; rewrite ?LI, ?LR; unfold apart, iwsz in *.
      - lia.
      - lia.
      - lia.
      - lia. }
    pose proof (SEPB _ Hbc) as SC.
    constructor; try assumption; try exact wbX_range;
      cbn [topX2 ix_hasw ix_L ix_lo ix_input ix_rest0 il_setw il_S il_As il_Aw il_NI il_NO ix_wb]; intros _; rewrite ?LI, ?LR; unfold apart, iwsz in *.
    - lia.
    - lia.
    - lia.
    - lia.
  Qed.

  (* [N4] the fresh window at the state's size iwsz (w_s (lv_w w')) (s_fresh's form; = iwsz s_a, lvw_wbits + PATG_wb) *)
  Notation s_blk w' junk := (updw_core (iset_window (iset_window_blk (w_s (lv_w w')) (@Some ZProg.blk 6%N)) (iarr_u8_of (gwb junk) 0 (iwsz (w_s (lv_w w'))))) (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w')) (only parsing).

  Lemma top_ask_block_evt : forall w' A junk m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18c x20 x21 x22 x23 x25 t3 t4 t5 t6 (fj : list byte),   (* [U] *)
    WINV w' -> PATG topX w' -> is_window_blk (w_s (lv_w w')) = None ->
    ix_ok (topX2 A m2) -> blk_ok A (WX) ->   (* [N4] *)
    ir_in (w_r w') = arr_len (ic_input (w_c w')) -> - 2^31 <= ir_ret (w_r w') < 2^31 ->
    rw_cells psegs m2 (bv_unsigned sp + -320)   (* [14] the 1.4 updatewindow saves *)
      [CB 8 fj; C8 x20; C8 (wz (ir_out (w_r w') - ir_left (w_r w'))); C8 x18c; C8 (wz S); C8 (wz (QO + ir_put (w_r w')));
       C8 (wz As); C8 (wz PC_LV_BACK)] ->
    iframeL topX (w_r w') m2 -> IREP m2 L (w_s (lv_w w')) (w_c (lv_w w')) -> iin m2 topX -> iout m2 L rest0 (w_c (lv_w w')) (ir_put (w_r w')) ->
    mem_inv psegs m2 -> stk psegs m2 lo (bv_unsigned sp + -320) -> rw_cells psegs m2 A [CB (Z.to_nat (WX)) junk] ->
    evt psegs (IFIN (ix_WF (topX2 A m2)) (topX2 A m2) (fin_rc SLeave w')
                 (mkW (s_blk w' junk) (w_c (lv_w w')) (w_r w')))
      (MS (mkR (wz PC_UW_RET) (wz (bv_unsigned sp + -320)) gp tp t0 t1 t2 (wz (QO + ir_put (w_r w'))) (wz (ir_out (w_r w') - ir_left (w_r w'))) (wz A)   (* [U-RG] ours, region names *)
               a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz As)
               (wz (ir_out (w_r w') - ir_left (w_r w'))) x20 x21 (wz (ir_have (w_r w'))) x23 x22 x25 (wz (ir_ret (w_r w')))   (* [14] the 1.4 allocation *)
               t3 t4 t5 t6)
          F (wz PC_UW_RET) fc None m2 (seg_rom psegs)).
  Proof.
    intros w' A junk m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x18c x20 x21 x22 x23 x25 t3 t4 t5 t6 fj HW' HP' EB XO2 BOK HIN HRR FRU FRI HREP IN2 OUT2 MI2 STK2 WJ.
    destruct (top_wfacts w' HW' HP') as (WF1 & RM & RWS & RO & ROP & RP & RL & RH & EWB & EMO & EWS & ENO & EOB). destruct top_lens as (LI & LR).
    assert (RIN : 0 <= ir_in (w_r w') < 2^31).
    { rewrite HIN. destruct HP' as (_ & _ & _ & _ & _ & _ & Pin & _). rewrite Pin. cbn [topX ix_input]. rewrite LI. lia. }
    (* [N4] the state's window size is the call's *)
    assert (EWB0 : is_wbits (w_s (lv_w w')) = wbX) by (rewrite lvw_wbits; exact (PATG_wb _ _ HP')).
    assert (EWZ : iwsz (w_s (lv_w w')) = WX) by (unfold iwsz; rewrite EWB0; reflexivity).
    eapply evt_cut.
    { eapply (leave_from_malloc_blockG UPDW_BLOCK (topX2 A m2) (lv_w w') A 6%N junk);
        [| exact XO2| reflexivity| reflexivity| rewrite EWZ; exact BOK| exact EB| exact WF1| exact EWB0| | |];
        cbn [lv_w w_r topX2 ix_rest0]; rewrite ?LR; unfold lv_o in *; try lia.
      unfold ILVM. cbn [lv_w w_r w_s w_c topX2 ix_sp ix_gp ix_tp ix_L ix_lo ix_F ix_fc ix_m0 ix_rest0 il_setw il_S il_As il_NI il_NO].
      do 22 eexists. split; [reflexivity|]. split; [exact FRU|]. split; [exact FRI|]. split; [exact STK2|].
      split. { destruct HREP as [ZS ST]. split; [exact (izs_setw _ _ _ A ZS)| exact (IST_setw _ _ _ A EB ST)]. }
      split; [exact IN2|]. split; [exact OUT2|]. split; [exact MI2|]. split; [apply munch_refl|]. split; [apply wmono_refl| rewrite EWZ; exact WJ]. }
    intros ms4 (x10' & x12' & x15' & x19' & x25' & H4). cbn [lv_w w_s w_c w_r] in H4.
    eapply evt_mono.
    { eapply (leave_tail (ix_WF (topX2 A m2)) (topX2 A m2) _ x10' x12' x15' x19' x25' ms4 H4 XO2); cbn [w_r topX2 ix_flush]; unfold lv_o in *; lia. }
    intros ms' H. cbn [w_r topX2 ix_flush fin_rc] in H |- *. fold (topX2 A m2) in H.
    unfold lv_w in EOB. cbn [w_c] in EOB. unfold lv_o. rewrite <- EOB. unfold s_fresh in H. exact H.
  Qed.

  Lemma zi_step_eq : forall s_a0 x0 inp0 gw ok ans s' zr ask,
    IREL s_a0 x0 -> ATY s_a0 -> ZC (zi_zcallP inp0 x0 aout) -> ans = wans_g gw ok ->
    inflate_p ans s_a0 (zi_zcallP inp0 x0 aout) fl = (s', zr, ask) ->
    exists s_c', zi_inflateP fl inp0 x0 aout ok
                 = (mkIZ s_c' (zr_strm zr), ZIface.zlength (zc_input (zi_zcallP inp0 x0 aout)) - zr_consumed zr, aout - ZIface.zlength (zr_output zr), zr_output zr, zr_rc zr)
                 /\ IREL s' (mkIZ s_c' (zr_strm zr)) /\ ATY s'.
  Proof.
    intros s_a0 x0 inp0 gw ok ans s' zr ask HI HA HZ -> E.
    destruct (zi_stepP fl s_a0 x0 inp0 aout gw ok HI HA HZ) as (s_c' & EZI & HIREL' & HATY' & _). cbv zeta in EZI, HIREL', HATY'.
    try change Z_NO_FLUSH with 0 in EZI, HIREL', HATY'. rewrite E in EZI, HIREL', HATY'. cbn [fst snd] in EZI, HIREL', HATY'.
    exists s_c'. split; [exact EZI|]. split; [exact HIREL'| exact HATY'].
  Qed.

  Lemma PATIq_of_PATG_w : forall X w' s_f, PATG X w' ->
    8 <= ix_wb X <= 15 ->   (* [N4] *)
    is_wrap s_f = is_wrap (w_s w') -> is_wbits s_f = is_wbits (w_s w') -> is_head s_f = is_head (w_s w') -> is_flags s_f = is_flags (w_s w') ->
    (is_mode s_f = is_mode (w_s w') \/ (is_mode s_f = MEM /\ is_flags (w_s w') = 0)) -> is_last s_f = is_last (w_s w') -> is_havedict s_f = is_havedict (w_s w') ->
    (forall i, 0 <= i < arr_len (is_window s_f) -> 0 <= arr_get (is_window s_f) i < 256) ->
    (GZF (is_flags (w_s w')) -> 0 <= is_check s_f < 2^32) ->   (* [N6] the check *)
    is_back s_f = is_back (w_s w') -> PATIq s_f.   (* [U] frz-w5 PATIq_of_PATG's last premise *)
  Proof. intros X [s c r] s_f. apply PATIq_of_PATG. Qed.

  Lemma s_blk_facts : forall s wb junk src e copy, WFACTS s -> 0 <= copy < 2^32 ->
    (forall j, e - copy <= j < e -> 0 <= arr_get src j < 256) ->
    let s' := updw_core (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 (iwsz s))) src e copy in   (* [N4] *)
    is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_head s' = is_head s /\ is_flags s' = is_flags s
    /\ is_mode s' = is_mode s /\ is_last s' = is_last s /\ is_havedict s' = is_havedict s
    /\ (forall i, 0 <= i < arr_len (is_window s') -> 0 <= arr_get (is_window s') i < 256)
    /\ is_window_blk s' = Some wb.
  Proof.
    intros s wb junk src e copy (Hwb & Hws & Hwn & Hwh & _) RC HS. cbv zeta.
    change (iset_window (iset_window_blk s (Some wb)) (iarr_u8_of (gwb junk) 0 (iwsz s))) with (s_fresh s wb junk).
    (* [N4] at the state's window bits (was = 15 / 32768) *)
    assert (HWF' : 8 <= is_wbits (s_fresh s wb junk) <= 15
                  /\ (is_wsize (s_fresh s wb junk) <> 0 -> is_wsize (s_fresh s wb junk) = 2 ^ is_wbits (s_fresh s wb junk))
                  /\ 0 <= uw_wnext0 (s_fresh s wb junk) < 2 ^ is_wbits (s_fresh s wb junk)
                  /\ 0 <= uw_whave0 (s_fresh s wb junk) <= 2 ^ is_wbits (s_fresh s wb junk)) by exact (conj Hwb (conj Hws (conj Hwn Hwh))).
    destruct HWF' as (Hwb' & Hws' & Hwn' & Hwh').
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zg_inflate_glue.updw_core_facts
      (s_fresh s wb junk) src e copy Hwb' Hws' Hwn' Hwh' RC
                ltac:(unfold s_fresh; cbn [is_window iset_window iset_window_blk]; intros i Hi; unfold iarr_u8_of; rewrite arr_get_init; apply junk_bytes) HS)
      as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    rewrite G1, G2, G3, G4, G5, G6, G7, G9. unfold s_fresh. cbn [is_wrap is_wbits is_head is_flags is_mode is_last is_havedict is_window_blk iset_window iset_window_blk].
    repeat (split; [reflexivity|]). split; [exact G8| reflexivity].
  Qed.

  Lemma top_pres_blk : forall A mb m',
    blk_ok A (WX) -> A + WX <= lo -> (forall b, In b LB -> apart A (WX) (blk_addr b) (blk_size b)) ->   (* [N4] *)
    (forall a, 0 <= a < 2^64 -> outside (ix_WF (topX2 A mb)) a -> (bv_unsigned sp <= a \/ in_block LB a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000 /\ ~ ralloc_static a)) ->
               m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF); (QO, QO + aout)] m m'.
  Proof.
    intros A mb m' (BA1 & _ & _ & BA4) BAlo SEPB AG a Ra (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    assert (OUTW : outside (ix_WF (topX2 A mb)) a).
    { assert (CL : bv_unsigned sp <= a \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b) \/ (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < 0x40000).
      { destruct HC as [H|[H|[H _]]]; [left; exact H| right; left; exact H| right; right; exact H]. }
      assert (OS : a < As \/ As + 7176 <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (SEPS _ Hb) as Q; unfold apart in Q; lia| lia]. }
      assert (OL : a < lo \/ bv_unsigned sp <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (BLB _ Hb); lia| lia]. }
      assert (OWn : a < A \/ A + WX <= a).
      { destruct CL as [H|[(b & Hb & Hr)|H]]; [lia| pose proof (SEPB _ Hb) as Q; unfold apart in Q; lia| lia]. }
      unfold ix_WF, ix_W; cbn [topX2 ix_L ix_lo ix_sp ix_rest0 il_setw il_S il_As il_Aw il_NO app outside ix_wb]; rewrite ?LR.
      unfold iwsz in *. repeat split; lia. }   (* [N4] *)
    exact (AG a Ra OUTW HC).
  Qed.

  Lemma top_env_blk : forall (p : bptr) A mb m' (spb spx : word) (stx : PState) (errx : word),
    blk_ok A (WX) -> A + WX <= lo ->   (* [N4] *)
    lx_env mb stx ((p, A, WX) :: OW) LB spb tp B lo errx canary ->
    munch (ix_WF (topX2 A mb)) mb m' -> wmono psegs mb m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned spx) -> bv_unsigned spx <= bv_unsigned sp ->
    lx_env m' stx ((p, A, WX) :: OW) LB spx tp B lo errx canary.
  Proof.
    intros p A mb m' spb spx stx errx (BA1 & _ & _ & BA4) BAlo ENVx MU WM MI' STK' SPX.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB). destruct top_lens as (LI & LR).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ X4 _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S il_NO ix_rest0] in X1, X4. rewrite LR in X4.
    pose proof ENVx as E0. unfold lx_env in E0. destruct E0 as (_ & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & _).
    destruct SIF as (SF1 & SF2 & _). unfold ZS_SIZEOF in SF2. destruct INU as (bu & Hbu & EU1 & EU2).
    pose proof (BLB _ Hbu) as RU.   (* [RG] region form, N4's WX *)
    pose proof (HBR _ _ _ bu (proj1 ENV) (in_or_app _ _ _ (or_intror Hbu))) as (_ & _ & _ & _ & R5).
    eapply (lx_env_munch (ix_WF (topX2 A mb)) mb m' stx ((p, A, WX) :: OW) LB spb spx tp B lo errx canary HFRAME ENVx MU WM MI' STK');
      [pose proof ENV as E9; unfold lx_env in E9; destruct E9 as (_ & _ & _ & _ & _ & _ & SPB9 & _); lia| |].
    - unfold ix_WF, ix_W. cbn [topX2 ix_L ix_lo ix_sp ix_rest0 il_setw il_S il_As il_Aw il_NO app ix_wb]. rewrite LR.
      constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]; unfold rclient_write_ok; cbn [fst snd].
      + left. lia.
      + left. lia.
      + right; right. exists (sp_, As, 7176). split; [right; apply in_or_app; left; unfold iblk_list; apply in_or_app; right; left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia.
      + right; right. exists bu. split; [right; apply in_or_app; right; exact Hbu|]. lia.   (* [RG] region form *)
      + right; right. exists (p, A, WX). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold iwsz. lia.
    - intros a Ha. unfold ix_WF, ix_W. cbn [topX2 ix_L ix_lo ix_sp ix_rest0 il_setw il_S il_As il_Aw il_NO app outside ix_wb]. rewrite LR.
      unfold iwsz in *. repeat split; lia.   (* [N4] *)
  Qed.

  (* [N4] the zcalloc / malloc route (dead on a harness stream; W5R keeps it) is not carried to W5N:
  Lemma top_ask_block_post : forall w' m1 m2 st' errv2 (p : bptr) A junk ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    munch (ix_W topX) m m1 -> wmono psegs m m1 -> rheap_pres (OW ++ LB) (bv_unsigned sp + -320) m1 m2 ->
    lx_env m2 st' ((p, A, 32768) :: OW) LB (wz (bv_unsigned sp + -320)) tp B lo errv2 canary -> ps_so st' = ps_so st -> ps_fa st' = ps_fa st ->
    blk_ok A 32768 -> A + 32768 <= lo -> (forall b, In b LB -> apart A 32768 (blk_addr b) (blk_size b)) ->
    IFIN (ix_WF (topX2 A m2)) (topX2 A m2) (fin_rc SLeave w')
         (mkW (s_blk w' junk) (w_c (lv_w w')) (w_r w')) ms' ->
    inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m (Some p) st' ms'.
  Proof.
    intros w' m1 m2 st' errv2 p A junk ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA BOK BAlo SEPB HFIN.
    pose proof (top_model_ask w' (Some (6%N, gwb junk)) EL HW' HP' EA) as EM.
    destruct (zi_step_eq s_a x inp (gwb junk) true _ _ _ _ HIREL HATY top_ZC eq_refl EM) as (s_c' & EZI & HIREL' & HATY').
    pose proof (top_iw SLeave w' EL HW' HP') as EIW. rewrite EA in EIW.
    destruct (top_cfacts SLeave w' EL HW' HP' I) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _). cbv zeta in *. cbn [fin_c] in *.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof (top_hasw_iff w' HP') as HIFF.
    assert (EB : is_window_blk (w_s (lv_w w')) = None).
    { unfold asked in EA. apply andb_prop in EA. destruct EA as [_ ENW]. unfold no_window in ENW. destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]. }
    assert (EWN : w = None) by (apply (proj2 HIFF); rewrite <- F9; exact EB).
    destruct (top_wfacts w' HW' HP') as (WF1 & _ & _ & RO & ROP & _).
    destruct (s_blk_facts (w_s (lv_w w')) 6%N junk (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w') WF1 ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    { intros j Hj. destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _) & _). apply POB. lia. }
    assert (HPQ' : PATIq (s_blk w' junk)).
    { apply (PATIq_of_PATG_w topX w' _ HP'); [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4| left; rewrite G5; exact F5| rewrite G6; exact F6| rewrite G7; exact F7| exact G8]. }
    assert (HIFF' : Some p = None <-> is_window_blk (s_blk w' junk) = None).
    { rewrite G9. split; intros E; discriminate E. }
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topX2 ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'. fold (topX2 A m2) in MU'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    destruct (top_data (topX2 A m2) (ix_WF (topX2 A m2)) (s_blk w' junk) (w_c (lv_w w')) (w_r w') m' (Some p) A s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4 ltac:(rewrite C8; destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _); cbn [topX ix_rest0] in Pout; rewrite Pout, (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    unfold inflate_post. exists t0, t1, t2, (wz (fin_rc SLeave w')), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, A, (PI + ic_next_in (w_c (lv_w w'))).
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w')))) = ic_next_out (w_c (lv_w w'))) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))) with (ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    change (Zlib_iface.iblocks (Some p) A sp_ As) with (iblk_list (Some p) A sp_ As).
    assert (EUNS : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a) by (intros a Ha; unfold wa; apply unsigned_lit; lia).
    split; [exact EMS|]. split.
    { unfold lx_post_env. split.
      { exists errv2. pose proof (top_env_blk p A m2 m' (wz (bv_unsigned sp + -320)) sp st' errv2 BOK BAlo ENV2 MU' WM' MI' STK' ltac:(lia)) as E9.
        rewrite EWN in E9. exact E9. }
      split; [exact FRM0|]. split; [|split; assumption].
      apply (top_pres_blk A m2 m' BOK BAlo SEPB).
      intros a Ra OUTW HC.
      { assert (OUTW1 : outside (ix_W topX) a).
        { revert OUTW. unfold ix_WF, ix_W. cbn [topX topX2 ix_L ix_lo ix_sp ix_rest0 il_setw il_S il_As il_Aw il_NO app outside]. intros (Q1 & Q2 & Q3 & Q4 & _). repeat split; assumption. }
        assert (CL : rclient_addr (OW ++ LB) (bv_unsigned sp + -320) a).
        { destruct HC as [H|[(b & Hb & Hr)|H]]; [left; lia| right; right; exists b; split; [apply in_or_app; right; exact Hb| exact Hr]| right; left; exact H]. }
        destruct (HPR a Ra CL) as [E2 W2]. split.
        + rewrite (MU' (wa a)) by (rewrite EUNS by lia; exact OUTW). rewrite E2. apply MU1. rewrite EUNS by lia. exact OUTW1.
        + intros H. apply WM'. apply W2. apply WM1. exact H. } }
    (split; [intros NE; exfalso; apply NE; exact EWN|]). (split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|]).
    (split; [exact PUB'|]). (split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]). (split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; exact ZR'| exact UARR']).
  Qed.

  Lemma TOP_ASK : forall w' ms1,
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> ATY (w_s w') -> PATG topX w' -> asked SLeave w' = true ->
    ILVM (ix_W topX) topX (lv_w w') PC_MALLOC (wz 32768) (fun _ => True) ms1 ->
    implM psegs (lib_malloc lops (z_wsize the_zapi)) st
          (inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m) ms1.
  Proof.
    intros w' ms1 EL HW' HA' HP' EA HM.
    change (lib_malloc lops (z_wsize the_zapi)) with (raw_malloc 32768).
    destruct (top_cfacts SLeave w' EL HW' HP' I) as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & C10).
    assert (EB : is_window_blk (w_s (lv_w w')) = None).
    { pose proof EA as EA0. unfold asked in EA0. apply andb_prop in EA0. destruct EA0 as [_ ENW]. unfold no_window in ENW. destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]. }
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    assert (E320 : bv_unsigned (wz (bv_unsigned sp + -320)) = bv_unsigned sp + -320) by (apply unsigned_lit; lia).
    apply (top_ask_malloc w' ms1 _ HM).
    intros x21 x22 x23 x26 x27 m1 r st' ms2 FRU FRI HREP1 IN1 OUT1 MU1 WM1 ENV1 PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & -> & MI2 & STK2 & ERR2 & AUX2 & HPR & EFA & ESO & HR).
    rewrite E320 in STK2, HPR.
    replace (ret_pc (wz PC_UW_RET)) with (wz PC_UW_RET) by (symmetry; apply ret_pc_even; [unfold PC_UW_RET; lia| reflexivity]).
    destruct (top_ask_rebase w' m1 m2 fj x18c x20 x21 HW' HP' EB HPR FRU FRI HREP1 IN1 OUT1) as (FRU2 & FRI2 & HREP2 & IN2 & OUT2).
    assert (HPRc : rheap_pres LB (bv_unsigned (wz (bv_unsigned sp + -320))) m1 m2).
    { rewrite E320. eapply rheap_pres_weaken; [exact HPR| lia| intros b Hb; apply in_or_app; right; exact Hb]. }
    destruct r as [p|].
    -
      destruct HR as (A & junk & -> & RBR & HP2 & WJ & _).
      destruct (top_newblk p A st' m2 RBR HP2) as (BOK & BAlo & SEPS & SEPB).
      pose proof (topX2_ok A m2 BOK BAlo SEPS SEPB) as XO2.
      assert (ENV2 : lx_env m2 st' ((p, A, 32768) :: OW) LB (wz (bv_unsigned sp + -320)) tp B lo errv2 canary).
      { apply (lx_env_heap m1 m2 st st' OW ((p, A, 32768) :: OW) LB (wz (bv_unsigned sp + -320)) tp B lo errv errv2 canary ENV1 HPRc HP2 MI2); [rewrite E320; exact STK2| exact ERR2| exact AUX2]. }
      eapply evt_mono; [exact (top_ask_block_evt w' A junk m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 x22 x23 x26 x27 t3 t4 t5 t6 HW' HP' EB XO2 BOK C9 C10 FRU2 FRI2 HREP2 IN2 OUT2 MI2 STK2 WJ)|].
      intros ms' HFIN.
      exact (top_ask_block_post w' m1 m2 st' errv2 p A junk ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA BOK BAlo SEPB HFIN).
    -
      destruct HR as (-> & HP2).
      assert (ENV2 : lx_env m2 st' OW LB (wz (bv_unsigned sp + -320)) tp B lo errv2 canary).
      { apply (lx_env_heap m1 m2 st st' OW OW LB (wz (bv_unsigned sp + -320)) tp B lo errv errv2 canary ENV1 HPRc HP2 MI2); [rewrite E320; exact STK2| exact ERR2| exact AUX2]. }
      eapply evt_mono; [exact (top_ask_null_evt w' m2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x21 x22 x23 x26 x27 t3 t4 t5 t6 HW' HP' EB FRU2 FRI2 HREP2 IN2 OUT2 MI2 STK2)|].
      intros ms' HFIN.
      exact (top_ask_null_post w' m1 m2 st' errv2 ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA HFIN).
  Qed.
  end of the [N4] edit *)

  (* W5R edit (unit-d           ): top_stmt commented out (it uses top_ask_pre); top_stmtR below.
  Lemma top_stmt : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    implM psegs (if (i_wantsP fl) inp x aout w then lib_malloc lops (z_wsize the_zapi) else ret lops None) st
          (inflate_postG_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz Z_INFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros. eapply implM_evt; [exact (top_loop t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)|]. intros ms1 HLP.
    destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
    pose proof HLP as (HST & HW' & HA' & HP'). cbn [fst snd] in HST, HW', HA', HP'.
    rewrite (top_iw stop w' EL HW' HP').
    assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
    { destruct stop as [|rc]; [exact I|]. cbn [fst] in HST.
      destruct HST as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & mm & _ & _ & H). exact H. }
    destruct (top_cfacts stop w' EL HW' HP' HRST) as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & C10).
    destruct (asked stop w') eqn:EA.
    - destruct stop as [|rc]; [|discriminate EA].
      eapply implM_evt; [exact (top_ask_pre w' ms1 HLP EA C9)|]. intros ms2 H2.
      exact (TOP_ASK w' ms2 EL HW' HA' HP' EA H2).
    - apply implM_ret. eapply evt_mono; [exact (top_noask stop w' ms1 HLP EA C9 C10)|].
      intros ms' H. exact (proj2 (top_noask_post stop w' ms' EL HW' HP' EA HRST H)).
  Qed.
  end of the W5R edit *)

  (** W5R (unit-d           ): the harness stream's window grant. top_ask_block_post at the R post (the window at
      the address M1's grant names); its proof is W5's with the address no longer an existential. *)
  Lemma top_ask_block_postR : forall w' m1 m2 st' errv2 (p : bptr) A junk (wj : list Z) ms',
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> PATG topX w' -> asked SLeave w' = true ->
    munch (ix_W topX) m m1 -> wmono psegs m m1 -> rheap_pres (OW ++ LB) (bv_unsigned sp + -320) m1 m2 ->
    lx_env m2 st' ((p, A, WX) :: OW) LB (wz (bv_unsigned sp + -320)) tp B lo errv2 canary -> ps_so st' = ps_so st -> ps_fa st' = ps_fa st ->
    blk_ok A (WX) -> A + WX <= lo -> (forall b, In b LB -> apart A (WX) (blk_addr b) (blk_size b)) ->   (* [N4] *)
    IFIN (ix_WF (topX2 A m2)) (topX2 A m2) (fin_rc SLeave w')
         (mkW (s_blk w' junk) (w_c (lv_w w')) (w_r w')) ms' ->
    inflate_postGR_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m
      (Some ((p, A), wj)) st' ms'.
  Proof.
    intros w' m1 m2 st' errv2 p A junk wj ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA BOK BAlo SEPB HFIN.
    assert (EWB0 : is_wbits (w_s (lv_w w')) = wbX) by (rewrite lvw_wbits; exact (PATG_wb _ _ HP')).   (* [N4] *)
    pose proof (top_model_ask w' (Some (6%N, gwb junk)) EL HW' HP' EA) as EM.
    destruct (zi_step_eq s_a x inp (gwb junk) true _ _ _ _ HIREL HATY top_ZC eq_refl EM) as (s_c' & EZI & HIREL' & HATY').   (* [RG] region form *)
    pose proof (top_iw SLeave w' EL HW' (LINV_of_PATG _ _ HP')) as EIW. rewrite EA in EIW.
    destruct (top_cfacts SLeave w' EL HW' (LINV_of_PATG _ _ HP') I) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _). cbv zeta in *. cbn [fin_c] in *.
    destruct (lvw_fields w') as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9). cbv zeta in *.
    pose proof (top_hasw_iff w' HP') as HIFF.
    assert (EB : is_window_blk (w_s (lv_w w')) = None).
    { unfold asked in EA. apply andb_prop in EA. destruct EA as [_ ENW]. unfold no_window in ENW. destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]. }
    assert (EWN : w = None) by (apply (proj2 HIFF); rewrite <- F9; exact EB).
    destruct (top_wfacts w' HW' HP') as (WF1 & _ & _ & RO & ROP & _).
    destruct (s_blk_facts (w_s (lv_w w')) 6%N junk (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w') WF1 ltac:(lia)) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    { intros j Hj. destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _) & _). apply POB. lia. }
    assert (HPQ' : PATIq (s_blk w' junk)).
    { apply (PATIq_of_PATG_w topX w' _ HP' wbX_range); [rewrite G1; exact F1| rewrite G2; exact F2| rewrite G3; exact F3| rewrite G4; exact F4| left; rewrite G5; exact F5| rewrite G6; exact F6| rewrite G7; exact F7| exact G8|
        | rewrite updw_core_back; cbn [is_back iset_window iset_window_blk]; exact (lvw_back w')].   (* [U] *)
      (* [N6] the check: the fresh window's updw_core keeps the leave's *)
      intros GZ. rewrite (proj1 (updw_core_cb _ _ _ _)). cbn [is_check iset_window iset_window_blk].
      destruct (top_wfacts w' HW' HP') as (_ & _ & _ & _ & _ & RP0 & _).
      (* without the facts about single fields: the case split would compare each of them again *)
      clear C1 C2 C3 C4 C5 C6 C7 C8 F1 F2 F3 F4 F5 F6 F7 F8 F9 G1 G2 G3 G4 G5 G6 G7 G8 G9.
      destruct w' as [s' c' r']. pose proof HP' as HP0. destruct HP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _ & POL & _) & _).
      cbn [w_s w_c w_r] in *.
      apply lvw_check_gz; [exact GZ| exact (PATG_gz_check topX s' c' r' HP' GZ)| exact POL| lia| exact POB]. }
    assert (HIFF' : Some p = None <-> is_window_blk (s_blk w' junk) = None).
    { rewrite G9. split; intros E; discriminate E. }
    destruct HFIN as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & HMEMF).
    pose proof HMEMF as (STK' & _ & _ & OUT' & MI' & MU' & WM'). cbn [topX2 ix_m0 ix_lo ix_sp ix_L ix_rest0 w_c w_r] in STK', OUT', MU', WM'. fold (topX2 A m2) in MU'.
    destruct top_blocks as ((BS1 & _ & _ & BS4) & BSlo & SEPS & BW & BLB).
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.   (* [RG] N4's 12 fields; region form otherwise *)
    destruct (top_data (topX2 A m2) (ix_WF (topX2 A m2)) (s_blk w' junk) (w_c (lv_w w')) (w_r w') m' (Some p) A s_c' HMEMF eq_refl eq_refl ltac:(symmetry; exact C5) C1 C3 C4 ltac:(rewrite C8; destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & Pout & _); cbn [topX ix_rest0] in Pout; rewrite Pout, (proj2 top_lens); lia) HIREL' HATY' HPQ' HIFF')
      as ((q1 & q2 & PUB') & ZR' & UARR').
    (* [N4] the post's window size: the post stream's wbits are the fresh state's (IREL), which are the call's *)
    assert (EWF : iwsz (s_blk w' junk) = WX) by (unfold iwsz; rewrite G2, EWB0; reflexivity). rewrite EWF in ZR'.
    assert (EWS : forall zs, i_wsz (mkIZ s_c' zs) = WX).
    { intros zs. pose proof (IREL_wbits _ _ HIREL') as EI. unfold i_wsz. cbn [iz_s] in EI |- *. rewrite <- EWF. unfold iwsz. rewrite EI. reflexivity. }
    unfold inflate_postGR_P. cbn [option_map]. change (fst (fst ((p, A), wj))) with p. change (snd (fst ((p, A), wj))) with A.   (* [RG] region form *)
    exists t0, t1, t2, (wz (fin_rc SLeave w')), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', q1, q2, (PI + ic_next_in (w_c (lv_w w'))).
    unfold i_okP. rewrite EIW. unfold i_windowP. rewrite EIW. unfold the_zapi. cbn [i_inflate i_total_in i_total_out zinst].
    rewrite EZI. cbn [zr_strm zr_consumed zr_output zr_rc zret_of_icall iz_z zs_total_in zs_total_out zstrm_of_icall].
    assert (ESL : ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w')))) = ic_next_out (w_c (lv_w w'))) by (apply zlength_slice; lia).
    change (Prelim.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))) with (ZIface.zlength (arr_slice (ic_outbuf (w_c (lv_w w'))) 0 (ic_next_out (w_c (lv_w w'))))).
    unfold Input.receive. rewrite ESL. destruct top_lens as (LI & _). rewrite arr_len_of_list in LI. rewrite LI.
    rewrite !EWS.   (* [N4] was: change of Zlib_iface.iblocks to iblk_list *)
    assert (EUNS : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a) by (intros a Ha; unfold wa; apply unsigned_lit; lia).
    split; [exact EMS|]. split.
    { unfold lx_post_env. split.
      { exists errv2. pose proof (top_env_blk p A m2 m' (wz (bv_unsigned sp + -320)) sp st' errv2 BOK BAlo ENV2 MU' WM' MI' STK' ltac:(lia)) as E9.
        rewrite EWN in E9. exact E9. }
      split; [exact FRM0|]. split; [|split; assumption].
      apply (top_pres_blk A m2 m' BOK BAlo SEPB).
      intros a Ra OUTW HC.
      { assert (OUTW1 : outside (ix_W topX) a).
        { revert OUTW. unfold ix_WF, ix_W. cbn [topX topX2 ix_L ix_lo ix_sp ix_rest0 il_setw il_S il_As il_Aw il_NO app outside]. intros (Q1 & Q2 & Q3 & Q4 & _). repeat split; assumption. }
        assert (CL : rclient_addr (OW ++ LB) (bv_unsigned sp + -320) a).
        { destruct HC as [H|[(b & Hb & Hr)|H]]; [left; lia| right; right; exists b; split; [apply in_or_app; right; exact Hb| exact Hr]| right; left; exact H]. }
        destruct (HPR a Ra CL) as [E2 W2]. split.
        + rewrite (MU' (wa a)) by (rewrite EUNS by lia; exact OUTW). rewrite E2. apply MU1. rewrite EUNS by lia. exact OUTW1.
        + intros H. apply WM'. apply W2. apply WM1. exact H. } }
    (split; [unfold wint; apply Z_to_bv_eqm; rewrite Z.mod_mod by lia; reflexivity|]).
    (split; [exact PUB'|]). (split; [unfold ZIface.zlength; unfold Prelim.zlength in LCL; lia|]). (split; [cbv beta iota delta [Spatial.holds Private.direct Private.shadow]; rewrite ER; exact ZR'| exact UARR']).
  Qed.

  Lemma TOP_ASKR : forall w' ms1,
    inf_loop ivar_ref fl (W0 s_a zc) = (SLeave, w') -> WINV w' -> ATY (w_s w') -> PATG topX w' -> asked SLeave w' = true ->
    ILVMz (ix_W topX) topX (lv_w w') (fun _ => True) ms1 ->
    implM psegs (infl_allocN (i_wszP fl inp x aout)) st   (* [N4] was infl_allocR (32768) *)   (* [RG] region form *)
          (inflate_postGR_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m) ms1.
  Proof.
    intros w' ms1 EL HW' HA' HP' EA HM.
    (* [N4] the grant's size: the window size of the stream after the call (IREL at the model's result), which is the
       final state's (s_blk_facts' wbits, lvw_wbits), the call's window bits (PATG_wb) *)
    pose proof (pow_wb_range wbX wbX_range) as HWR.
    assert (EWZ : iwsz (w_s (lv_w w')) = WX) by (unfold iwsz; rewrite lvw_wbits; f_equal; exact (PATG_wb _ _ HP')).
    assert (EWX : i_wszP fl inp x aout = WX * 1).   (* [RG] region form *)
    { pose proof (top_model_ask w' (Some (6%N, gwb [])) EL HW' HP' EA) as EM.
      destruct (zi_step_eq s_a x inp (gwb []) true _ _ _ _ HIREL HATY top_ZC eq_refl EM) as (s_c' & EZI & HIREL' & _).
      destruct (top_wfacts w' HW' HP') as (WF1 & _ & _ & RO & ROP & _).
      destruct (s_blk_facts (w_s (lv_w w')) 6%N [] (ic_outbuf (w_c w')) (ir_put (w_r w')) (lv_o w') WF1 ltac:(lia)) as (_ & G2 & _).
      { intros j Hj. destruct HP' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (POB & _) & _). apply POB. lia. }
      pose proof (IREL_wbits _ _ HIREL') as EI. cbn [iz_s] in EI. cbv beta iota in EI.
      unfold i_wszP. rewrite EZI. cbn [fst]. unfold i_wsz, iwsz.   (* [RG] *) cbn [iz_s]. rewrite EI. cbv zeta in G2. rewrite G2, lvw_wbits, Z.mul_1_r.
      f_equal. exact (PATG_wb _ _ HP'). }
    assert (ERN : rtz_n (WX) 1 = WX) by (unfold rtz_n; rewrite Z.mul_1_r; destruct (Z.eqb_spec (WX) 0); lia).
    destruct (top_cfacts SLeave w' EL HW' (LINV_of_PATG _ _ HP') I) as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & C10).
    assert (EB : is_window_blk (w_s (lv_w w')) = None).
    { pose proof EA as EA0. unfold asked in EA0. apply andb_prop in EA0. destruct EA0 as [_ ENW]. unfold no_window in ENW. destruct (is_window_blk (w_s (lv_w w'))); [discriminate ENW| reflexivity]. }
    pose proof top_ix_ok as XO. destruct XO as [X1 _ _ _ _ _ _ _ _ _ _ _]. cbn [topX ix_L ix_lo ix_sp il_S] in X1.
    assert (E320 : bv_unsigned (wz (bv_unsigned sp + -320)) = bv_unsigned sp + -320) by (apply unsigned_lit; lia).
    destruct HM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & x18c & x20 & x21 & x22 & x23 & x25 & t3 & t4 & t5 & t6 & fj & m1 & -> & FRU & FRI & STK1 & HREP1 & IN1 & OUT1 & MI1 & MU1 & WM1 & _).
    cbn [topX ix_sp ix_gp ix_tp ix_L ix_lo ix_F ix_fc ix_m0 ix_rest0 il_NO il_As lv_w w_r w_s w_c] in *. fold topX in *.
    assert (ENV1 : lx_env m1 st OW LB (wz (bv_unsigned sp + -320)) tp B lo errv canary).
    { apply (top_env (ix_W topX) m1 (wz (bv_unsigned sp + -320)) st errv ENV MU1 WM1 MI1); [rewrite E320; exact STK1| rewrite E320; lia| left; reflexivity]. }
    rewrite EWX. unfold infl_allocN.   (* [N4] was: unfold infl_allocR *)
    eapply (rtz_alloc MALLOC HBR HFRAME _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 st OW LB (WX) 1 lo B errv canary);
      [ exact ENV1 | rewrite E320; unfold Z_INFLATE_STACK, RMALLOC_STACK in LOSP; unfold RMALLOC_STACK; lia | rewrite EWZ; reflexivity | reflexivity | lia | lia | lia | ].
    intros p A junk st' m2 errv2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ENV2 HPR EFA ESO RBR WJ.
    rewrite ERN in ENV2, RBR, WJ.   (* [N4] was: change (rtz_n 32768 1) with 32768 *)
    rewrite E320 in HPR.
    cbv beta.
    eapply implM_pick with (bs := map bv_unsigned junk).
    apply implM_ret.
    replace (ret_pc (wz PC_UW_RET)) with (wz PC_UW_RET) by (symmetry; apply ret_pc_even; [unfold PC_UW_RET; lia| reflexivity]).
    destruct (top_ask_rebase w' m1 m2 fj x18c x20 x21 HW' HP' EB HPR FRU FRI HREP1 IN1 OUT1) as (FRU2 & FRI2 & HREP2 & IN2 & OUT2).
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & _ & _ & _ & STK2 & _ & _ & _ & _ & MI2). rewrite E320 in STK2.
    destruct (top_newblk p A st' m2 RBR HP2) as (BOK & BAlo & SEPS & SEPB).
    pose proof (topX2_ok A m2 BOK BAlo SEPS SEPB) as XO2.
    eapply evt_mono; [exact (top_ask_block_evt w' A junk m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 x18c x20 x21 x22 x23 x25 u3 u4 u5 u6 fj HW' HP' EB XO2 BOK C9 C10 FRU2 FRI2 HREP2 IN2 OUT2 MI2 STK2 WJ)|].
    intros ms' HFIN.
    exact (top_ask_block_postR w' m1 m2 st' errv2 p A junk _ ms' EL HW' HP' EA MU1 WM1 HPR ENV2 ESO EFA BOK BAlo SEPB HFIN).
  Qed.

  Lemma top_stmtR : forall t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    implM psegs (if (i_wantsP fl) inp x aout w then infl_allocN (i_wszP fl inp x aout) else Monad.mret None) st   (* [N4] *)   (* [RG] region form *)
          (inflate_postGR_P R fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st LB S PI QO inp old x aout w Aw sp_ As lo B canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz Z_INFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros. eapply implM_evt; [exact (top_loop t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)|]. intros ms1 HLP.
    destruct (inf_loop ivar_ref fl (W0 s_a zc)) as [stop w'] eqn:EL.
    pose proof HLP as (HST & HW' & HA' & HPL). cbn [fst snd] in HST, HW', HA', HPL.
    rewrite (top_iw stop w' EL HW' HPL).
    assert (HRST : match stop with SRet rc => rc = Z_NEED_DICT -> RST w' | SLeave => True end).
    { destruct stop as [|rc]; [exact I|]. cbn [fst] in HST.
      destruct HST as (x1 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & mm & _ & _ & H). exact H. }
    destruct (top_cfacts stop w' EL HW' HPL HRST) as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & C10).
    destruct (asked stop w') eqn:EA.
    - destruct stop as [|rc]; [|discriminate EA].
      (* [N4] the ask needs a window to fill: PATG (the header window 0's PATG0 never asks) *)
      destruct HPL as [HP'|[HP0|HPz]]; [| exfalso; rewrite (asked0 SLeave w' HP0) in EA; discriminate EA
                                       | exfalso; rewrite (asked_z SLeave w' HW' HPz) in EA; discriminate EA].   (* [N6] *)
      assert (HLP' : ILEAVE topX w' ms1 /\ WINV w' /\ ATY (w_s w') /\ PATG topX w') by exact (conj HST (conj HW' (conj HA' HP'))).
      eapply implM_evt; [exact (top_ask_preR w' ms1 HLP' EA C9)|]. intros ms2 H2.
      exact (TOP_ASKR w' ms2 EL HW' HA' HP' EA H2).
    - apply implM_ret. eapply evt_mono; [exact (top_noask stop w' ms1 HLP EA C9 C10)|].
      intros ms' H. apply postGR_P_of_postG_P_None.   (* [RG] region form *)
      destruct HPL as [HP'|[HP0|HPz]].
      + exact (proj2 (top_noask_post stop w' ms' EL HW' HP' EA HRST H)).
      + exact (proj2 (top_noask_post0 stop w' ms' EL HW' HP0 HRST H)).   (* [N4] the header window 0 *)
      + (* [N6] a gzip header: the loop returns only from DICT / MEM / SYNC, so this call left *)
        destruct stop as [|rc].
        2:{ exfalso. destruct (inf_loop_ret_mode fl (W0 s_a zc) rc w' EL) as (NH & NB).
            destruct HPz as (_ & _ & _ & [M|M] & _); [exact (NH M)| exact (NB M)]. }
        exact (proj2 (top_noask_postz w' ms' EL HW' HPz H)).
  Qed.
End TOP.
End WithCeiling0.


