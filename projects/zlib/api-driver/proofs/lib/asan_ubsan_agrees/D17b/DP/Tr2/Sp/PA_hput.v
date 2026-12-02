(*                        (api r2         , lps         ; for       ,                      ): D17b/DP/Tr2/Sp/PA_hput.v = the 11-15
   w2 D17b/DP/Sp/PA_hput.v (md5                                 ) RETARGETED to the r2 plain vocabulary by                        imports to D17b/DP/Tr2
   {PSpFrame, ArmStmtP, LibRepP} and the Tr2/Sp twins; P_zalloc / PA_zsite / PA_mut dropped, pword / pws_pword / arena_chain_keep proved Local (   ); after the imports only: V ac_sp F + 536 -> + 520 (19 x),
   V end ac_sp F + 1184 -> + 1168 (6 x) (r2 P_V_OFF 520, P_V_OFF + 648 = 1168), pactx_ok's 7th name PKC (3 x, CHANGES C1),
   pconsts_transport's two band premises discharged in place (5 x,    ), fully qualified D17b.DP.Sp.{A_noteGO, PA_fr_lib}
   names -> D17b.DP.Tr2.Sp (9 x). Same module and lemma names, same statements up to those frame numbers. The 11-15
   history comments below keep their old numbers. *)
(*                     AN Orig/ EDITION of mmap-port's text         , for the ORIGINAL plain image, made as a DIFF for
   the owner's YES (my note -keep-chain-pa-hput-red-0255): V at ac_sp F + 536 (was the patched 496); V's end bound
   ac_sp F + 1184 (was the patched 1144); the original invariant's band PCONSTS_any after vm_wf in the three
   destructures; minvc_reframe_h takes PCONSTS_any F m' and its three callers give it by PA_minv.pconsts_transport;
   arena_chain_noteWX is stated over A_noteGO.noteW_G at a call sp <= ac_sp F (the patched noteW_A is not in the
   original's PA_note; its one other citer, the call-form P_mut27T, has no product); the 8 side goals of
   PA_minv.wpres_cons_V get `unfold P_V_OFF` before lia (on the original P_V_OFF is a Definition lia does not see);
   the two destructures of the destructor-entry invariant MKc get one more slot (MemInvPKc's 4th conjunct is the band).
   Nothing else changed. *)
(* mmap-port            (r2, the librep-rev2 rebase): hput_siteP, the plain twin of A_sites.hput_siteA (dsl_hput filing a K_RAW / K_ZBUF buffer from an arm frame, the old object killed through kill_stmtP), now with rev2's pay_arena placement, its AR4 / HW premises and the kill_post < 2^64 spots; plus grow_words_outside. Its machine part is hand-written over the base P_mut_lib.tr_hput1 / tr_hput2 and P_hclear.P_dsl_hclear_seg (P_dsl_hput_seg / P_dsl_hput_tail, source                       ); the rest is extracted from A_sites and ported; generator                             Shared site (claimed       ). REPLACE. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of PA_hput.sub.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(* [comment removed for export]












 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (* route X on P (          ): the heap apartness helpers *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require A_noteGO.   (*         Orig/ edition: noteW_G, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_u16_u64 P_hclear P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_note.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(*             (RULING    ;       's word of       ): three small pure facts of 11-15 modules this file imported only for them,
   proved here under the SAME names and Local, so nothing clashes with the Tr2 twins of PA_mut / PA_zsite / A_sitesHP:
   pword, pws_pword (11-15 D17b/DP/Sp/PA_mut.v:127 and :253; also A_sitesHP.v:53-58), arena_chain_keep (PA_zsite.v:104). *)
Local Definition pword (slot : N) (cs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) cs (0, 0, 0))).
Local Lemma pws_pword : forall c slot, (N.to_nat slot < length (mv_h c))%nat -> nthN slot (pws c) 0 = pword slot (mv_h c).
Proof.
  intros c slot LT. unfold pws, pword. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.
Local Lemma arena_chain_keep : forall m m' head ar LA,
  (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
Qed.

(* ==================================================================================================================== *)
(** ** mmap-port             plain dsl_hput as the two machine pieces of U's H_hput (P_dsl_hput_seg / P_dsl_hput_tail), composed
    from the base P_mut_lib.tr_hput1 / tr_hput2 (prologue + inlined choice + [jal dsl_hclear] ; the slot stores + return) and
    P_hclear.P_dsl_hclear_seg (plain calls dsl_hclear where UBSan inlines it). Plain's register layout: s2 = V, s3 = kind. *)
(* ==================================================================================================================== *)
Definition hput_list (hs : list (Z * Z * Z)) (i : nat) (e : Z * Z * Z) : list (Z * Z * Z) := firstn i hs ++ e :: skipn (S i) hs.

Lemma hput_list_length : forall hs i e, (i < length hs)%nat -> length (hput_list hs i e) = length hs.
Proof. intros hs i e H. unfold hput_list. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.
Lemma hput_list_wf : forall hs i e, Forall h_wf hs -> h_wf e -> Forall h_wf (hput_list hs i e).
Proof.
  intros hs i e WF We. unfold hput_list. apply Forall_app. split; [apply Forall_firstn'; exact WF|].
  constructor; [exact We|]. apply Forall_skipn'. exact WF.
Qed.
Lemma hput_wf : forall v i e, vmc_wf v -> (i < NHANDLES)%nat -> h_wf e -> vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h v (hput_list (mv_h v) i e)).
Proof.
  intros v i e WF Hi He. apply set_h_wf; [exact WF | | apply hput_list_wf; [exact (wf_h v WF) | exact He]].
  rewrite hput_list_length; [exact (wf_h_len v WF) | rewrite (wf_h_len v WF); exact Hi].
Qed.
Lemma hput_list_at : forall pre e0 post e, hput_list (pre ++ e0 :: post) (length pre) e = pre ++ e :: post.
Proof.
  intros pre e0 post e. unfold hput_list. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
  rewrite skipn_app. replace (S (length pre) - length pre)%nat with 1%nat by lia. rewrite skipn_all2 by lia. reflexivity.
Qed.
(** clearing then storing = storing *)
Lemma hput_after_hclear : forall hs i e, (i < length hs)%nat -> hput_list (hclear_list hs i) i e = hput_list hs i e.
Proof.
  intros hs i e Hi. unfold hput_list, hclear_list.
  rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag, firstn_firstn, Nat.min_id by lia. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app, length_firstn, Nat.min_l by lia. replace (S i - i)%nat with 1%nat by lia.
  rewrite skipn_firstn_comm. replace (i - S i)%nat with 0%nat by lia. cbn. reflexivity.
Qed.
Lemma hput_list_set_nth0 : forall (hs : list (Z * Z * Z)) i e, (i < length hs)%nat -> hput_list hs i e = set_nth i hs e.
Proof.
  intros hs i e H. unfold hput_list. revert i H. induction hs as [|x hs IH]; intros [|i] H; cbn in H |- *; try lia; [reflexivity|].
  f_equal. apply IH. lia.
Qed.
Lemma chb_eq_u8 : forall v P, chb v P = u8_val v P.
Proof. intros v P. unfold chb, u8_val, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma chpc_eq_u8 : forall v, chpc v = u8_pc v.
Proof. intros v. unfold chpc, u8_pc. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma set_h_set_h : forall v a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h v a) b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h v b.
Proof. intros v a b. destruct v. reflexivity. Qed.

(* ================================================================= *)
(** ** the tail: P_HPUT_RET .. ret, over ANY record (the destructor may have run before it) *)
(* ================================================================= *)
Definition P_hput_tail_post (ra : word) (x3 x4 : word) (s0 s1 : word) (x16 x17 : word) (s2 s3 s4 : word) (x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (vv : vmc) (slot kind p n : Z) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) /\ stk psegs m' lo sp.

Lemma P_dsl_hput_tail : forall (sp vA : Z) (vv : vmc) (slot kind p n lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra s0 s1 s2 s3 s4 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA vv -> vmc_wf vv -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
  0 <= slot < 16 -> 0 <= kind < 2^31 -> zu64 p -> zu64 n ->
  stk psegs m lo (sp + -48) -> AddrP.img_hi <= lo -> lo + 48 <= sp -> sp + 48 <= vA -> sp <= 2^64 ->
  rw_cells psegs m (sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (P_hput_tail_post ra x3 x4 s0 s1 x16 x17 s2 s3 s4 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp vA vv slot kind p n lo m)
    (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_HPUT_RET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V WF AL VP VB MI SL HK Hp Hn ST ILO LO SEPV SPH FR. unfold VSIZE in *. unfold zu64 in Hp, Hn.
  pose proof (wf_h_len vv WF) as HL. unfold NHANDLES in HL.
  eapply (tr_hput2 _ (sp + -48) vA lo kind p n slot vv m F fc ra s0 s1 s2 s3 s4); [exact V| exact WF| exact MI| lia| lia| exact FR| exact ST| exact ILO| lia| lia| lia| lia| lia|].
  intros m' y10 V' ST' MU' WM' MI'.
  apply evt_done. unfold P_hput_tail_post. exists x5, x6, x7, y10, x11, x12, x13, x14, x15, m'.
  replace (sp + -48 + 48) with sp in ST' |- * by lia.
  split; [reflexivity|].
  split; [eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [exact WM'|]. split; [exact MI'|]. split; [| exact ST'].
  rewrite hput_list_set_nth0 by lia. exact V'.
Qed.

(* ================================================================= *)
(** ** the head: entry .. dsl_hclear's exits, as a CPS segment with the kill exits open *)
(* ================================================================= *)
Section PHead.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind p n lo : Z) (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : zu64 p.
  Hypothesis Hn : zu64 n.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SEPV : sp + 48 <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis ILO : AddrP.img_hi <= lo.
  Definition P_hput_slot : Z := (u8_val v payload) mod 16.
  Definition P_hput_v1 : vmc := set_pc v (u8_pc v).
  (** the record dsl_hput leaves (whatever the victim was) *)
  Definition P_hput_vmc : vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h P_hput_v1 (hput_list (mv_h v) (Z.to_nat P_hput_slot) (kind, p, n)).
  Lemma P_hput_slot_range : 0 <= P_hput_slot < 16.
  Proof. unfold P_hput_slot. apply Z.mod_pos_bound. lia. Qed.

  Lemma P_dsl_hput_seg : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z) (x11 x12 x13 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    nth_error (mv_h v) (Z.to_nat P_hput_slot) = Some (k0, p0, n0) ->
    (* the return continuation: no destructor ran (slot empty, or a kind without one) *)
    (k0 <> 3 -> k0 <> 4 -> forall (m' : word -> option byte) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA P_hput_vmc -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' -> stk psegs m' lo sp ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * P_hput_slot, vA + 192 + 24 * P_hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* the K_DEF exit: at deflateEnd's entry, slot cleared, a0 = the victim, ra = P_HPUT_RET, dsl_hput's frame live *)
    (k0 = 3 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h P_hput_v1 (hclear_list (mv_h v) (Z.to_nat P_hput_slot))) -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * P_hput_slot, vA + 192 + 24 * P_hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                             (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 P_hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* the K_INF exit: at inflateEnd's entry *)
    (k0 = 4 -> forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h P_hput_v1 (hclear_list (mv_h v) (Z.to_nat P_hput_slot))) -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' ->
       stk psegs m' lo (sp + -48) -> rw_cells psegs m' (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       munch [(vA + 16, vA + 24); (vA + 192 + 24 * P_hput_slot, vA + 192 + 24 * P_hput_slot + 24); (sp - 48, sp)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 P_HPUT_RET) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                             (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 P_hput_slot) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n) x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q k0 p0 n0 x11 x12 x13 V PB MI ST NTH KR K3 K4.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof P_hput_slot_range as SR.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (WF1 : vmc_wf P_hput_v1) by (unfold P_hput_v1; apply u8_wf; [exact WF| exact PCFE]).
    assert (HV1 : mv_h P_hput_v1 = mv_h v) by reflexivity.
    assert (PBT : forall W mm mm', u8ro psegs mm (mv_prog v) payload -> munch W mm mm' ->
                    (forall iv, In iv W -> lo <= fst iv) -> u8ro psegs mm' (mv_prog v) payload).
    { intros W mm mm' H MUx HW. unfold u8ro in *. eapply bytes_at_transport; [exact H| exact MUx|].
      clear -HW SEPP PL. induction W as [|[a b] W IH]; cbn [disjoint_from]; [exact I|].
      split; [left; pose proof (HW (a, b) (or_introl eq_refl)); cbn in *; lia| apply IH; intros iv Hiv; apply HW; right; exact Hiv]. }
    (* tr_hput1: prologue, the inlined choice byte, jal dsl_hclear *)
    eapply (tr_hput1 Q sp vA lo kind p n v payload m F fc); [exact V| exact WF| exact MI| lia| lia| exact SP16| exact PB| exact PL| exact SEPP
      | exact PCFE| exact FEPL| exact ST| exact ILO| exact LO| exact HK| lia| lia|].
    cbv zeta. intros m1 y12 V1 FR1 ST1 MU1 WM1 MI1.
    rewrite chb_eq_u8 in *. rewrite chpc_eq_u8 in V1. fold P_hput_slot in *. fold P_hput_v1 in V1.
    assert (PB1 : u8ro psegs m1 (mv_prog v) payload) by (eapply PBT; [exact PB| exact MU1| cbn; intros iv [<-|[<-|[]]]; cbn; lia]).
    eapply (P_dsl_hclear_seg _ vA P_hput_slot P_hput_v1 k0 p0 n0 m1 F fc); [exact V1| exact WF1| lia| unfold VSIZE; lia| exact MI1| exact SR| rewrite HV1; exact NTH| | | |].
    - (* empty slot: back in dsl_hput, then its tail *)
      intros K0 y11' y12'. rewrite (ret_pc_even P_HPUT_RET) by (unfold P_HPUT_RET; cbn; lia).
      eapply (tr_hput2 _ (sp - 48) vA lo kind p n P_hput_slot P_hput_v1 m1 F fc x1 x8 x9 x18 x19 x20); [exact V1| exact WF1| exact MI1| lia| lia| exact FR1| exact ST1| exact ILO| lia| lia| lia| lia| lia|].
      intros m3 y10 V3 ST3 MU3 WM3 MI3.
      replace (sp - 48 + 48) with sp in ST3 |- * by lia.
      eapply (KR ltac:(lia) ltac:(lia) m3 x1 x5 x6 x7 y10 y11' y12' (Z_to_bv 64 n) x14 x15 x16 x17); [| eapply PBT; [exact PB1| exact MU3| cbn; intros iv [<-|[]]; cbn; lia]| exact MI3| exact ST3| | eapply wmono_trans; [exact WM1| exact WM3]].
      + unfold P_hput_vmc. rewrite <- HV1, hput_list_set_nth0 by (rewrite HV1; lia). exact V3.
      + eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia.
    - (* a kind without destructor: slot cleared, back in dsl_hput, then its tail *)
      intros K0 K3' K4' m2 y11' y12' y13' V2 MU2 WM2 MI2. rewrite (ret_pc_even P_HPUT_RET) by (unfold P_HPUT_RET; cbn; lia).
      assert (FR2 : rw_cells psegs m2 (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1)) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      assert (ST2 : stk psegs m2 lo (sp - 48)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      assert (WF2 : vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h P_hput_v1 (hclear_list (mv_h P_hput_v1) (Z.to_nat P_hput_slot)))).
      { apply set_h_wf; [exact WF1| rewrite hclear_list_length; rewrite HV1; [exact HL| lia]| apply hclear_list_wf; exact (wf_h _ WF1)]. }
      eapply (tr_hput2 _ (sp - 48) vA lo kind p n P_hput_slot _ m2 F fc x1 x8 x9 x18 x19 x20); [exact V2| exact WF2| exact MI2| lia| lia| exact FR2| exact ST2| exact ILO| lia| lia| lia| lia| lia|].
      intros m3 y10 V3 ST3 MU3 WM3 MI3.
      replace (sp - 48 + 48) with sp in ST3 |- * by lia.
      assert (PB2 : u8ro psegs m2 (mv_prog v) payload) by (eapply PBT; [exact PB1| exact MU2| cbn; intros iv [<-|[]]; cbn; unfold VH_OFF; lia]).
      eapply (KR ltac:(lia) ltac:(lia) m3 x1 x5 x6 x7 y10 y11' y12' y13' x14 x15 x16 x17); [| eapply PBT; [exact PB2| exact MU3| cbn; intros iv [<-|[]]; cbn; lia]| exact MI3| exact ST3| | eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]].
      + unfold P_hput_vmc. rewrite set_h_set_h in V3.
        assert (EH : mv_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h P_hput_v1 (hclear_list (mv_h P_hput_v1) (Z.to_nat P_hput_slot))) = hclear_list (mv_h v) (Z.to_nat P_hput_slot))
          by (rewrite HV1; destruct P_hput_v1; reflexivity).
        rewrite EH in V3.
        rewrite <- hput_list_set_nth0 in V3 by (rewrite hclear_list_length; lia). rewrite hput_after_hclear in V3 by lia. exact V3.
      + eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]]];
          unfold sub_fp; cbn [outside]; unfold VH_OFF; intros; lia.
    - (* K_DEF: deflateEnd's entry *)
      intros EK m2 y11' y12' y13' V2 MU2 WM2 MI2.
      assert (FR2 : rw_cells psegs m2 (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1)) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      assert (ST2 : stk psegs m2 lo (sp - 48)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      replace (sp - 48) with (sp + -48) in * by lia.
      eapply (K3 EK m2 x5 x6 x7 y11' y12' y13' x14 x15 x16 x17); [rewrite <- HV1; exact V2| eapply PBT; [exact PB1| exact MU2| cbn; intros iv [<-|[]]; cbn; unfold VH_OFF; lia]
        | exact MI2| exact ST2| exact FR2| | eapply wmono_trans; [exact WM1| exact WM2]].
      eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; unfold VH_OFF; intros; lia.
    - (* K_INF: inflateEnd's entry *)
      intros EK m2 y11' y12' y13' V2 MU2 WM2 MI2.
      assert (FR2 : rw_cells psegs m2 (sp - 48) (hput_frame x20 x19 x18 x9 x8 x1)) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      assert (ST2 : stk psegs m2 lo (sp - 48)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; unfold VH_OFF; lia]).
      replace (sp - 48) with (sp + -48) in * by lia.
      eapply (K4 EK m2 x5 x6 x7 y11' y12' y13' x14 x15 x16 x17); [rewrite <- HV1; exact V2| eapply PBT; [exact PB1| exact MU2| cbn; intros iv [<-|[]]; cbn; unfold VH_OFF; lia]
        | exact MI2| exact ST2| exact FR2| | eapply wmono_trans; [exact WM1| exact WM2]].
      eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; unfold VH_OFF; intros; lia.
  Qed.
End PHead.


(* ---- from U_fr_td.v (md5         ) ---- *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section FrTd.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (* ------------------------------------------------------------------ *)
  (** ** handle lists in the two vocabularies *)
  (* ------------------------------------------------------------------ *)
  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
  Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.
End FrTd.

(* ---- from A_sites.v (md5         ) ---- *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Sites.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (* ------------------------------------------------------------------ *)
  (** *** dsl_hput(&V, kind, p, n) of a fresh K_RAW / K_ZBUF object     *)
  (* ------------------------------------------------------------------ *)
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.   (* route X (          ): the file law with the pre-grant          (ArmStmtU) *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  #[local] Abbreviation KILLD := (@z_killD PState bptr zkill_def zkill_inf).

  (* [comment removed for export] *)
  Lemma hput_list_set_nth : forall (hs : list (Z * Z * Z)) i e, (i < length hs)%nat -> hput_list hs i e = set_nth i hs e.
  Proof.
    induction hs as [|x hs IH]; intros [|i] e Hi; cbn in Hi |- *; try lia; unfold hput_list; cbn; [reflexivity|].
    f_equal. rewrite <- (IH i e) by lia. unfold hput_list. reflexivity.
  Qed.
  Lemma pws_set_h : forall c hs, pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c hs) = map (fun x : Z * Z * Z => snd (fst x)) hs.
  Proof. intros c hs. reflexivity. Qed.
  Lemma sd_h_sd_h : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
  Proof. intros d h1 h2. destruct d; reflexivity. Qed.
  Lemma d_h_sd_h : forall (d : DS) h, d_h (sd_h d h) = h.
  Proof. intros d h. destruct d; reflexivity. Qed.
  Lemma sd_blocks_same : forall (d : DS), sd_blocks d (d_blocks d) = d.
  Proof. intros d. destruct d; reflexivity. Qed.
  Lemma kill_frame_refl : forall (d : DS), kill_frame d d.
  Proof. intros d. constructor; [symmetry; apply sd_blocks_same| apply incl_refl]. Qed.
  Lemma set_nthN_twice : forall {A} (l : list A) i (a b : A), set_nthN i (set_nthN i l a) b = set_nthN i l b.
  Proof. intros A l i a b. rewrite !set_nthN_set_nth. apply set_nth_set_nth. Qed.
  Lemma nthN_set_nthN_same : forall {A} (l : list A) i (a d0 : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l a) d0 = a.
  Proof. intros A l i a d0 Hi. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact Hi. Qed.
  Lemma nthN_set_nthN_other : forall {A} (l : list A) i j (a d0 : A), j <> i -> nthN j (set_nthN i l a) d0 = nthN j l d0.
  Proof. intros A l i j a d0 NE. rewrite !nthN_nth, set_nthN_set_nth. apply nth_set_nth_other. lia. Qed.
  (** the chain's head is a payload block once it is not one of the four scratch blocks (LibRepU revision           ) *)
  Lemma head_in_pay_arena : forall (b : block) LA, (5 <= length (b :: LA))%nat -> In b (pay_arena (b :: LA)).
  Proof.
    intros b LA HL. unfold pay_arena. cbn [length] in HL |- *.
    destruct (length LA) as [|[|[|[|k]]]] eqn:E; try lia. replace (S (S (S (S (S k)))) - 4)%nat with (S k) by lia. cbn. left. reflexivity.
  Qed.
  Lemma head_in_lib_arena : forall (b : block) LA, (4 <= length (b :: LA))%nat -> In b (lib_arena (b :: LA)).
  Proof.
    intros b LA HL. unfold lib_arena. cbn [length] in HL |- *.
    destruct (length LA) as [|[|[|k]]] eqn:E; try lia. replace (S (S (S (S k))) - 3)%nat with (S k) by lia. cbn. left. reflexivity.
  Qed.

  (** what slot i of V holds, and what the library representation says about it (su U_fr_td.slot_facts over the law texts) *)
  Lemma slot_factsA : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64
      /\ (kd = K_RAW <-> exists bs, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_raw bs))
      /\ (kd = K_ZBUF <-> exists bs, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_zbuf bs))
      /\ p = nthN (Z.to_N i) (pws c) 0.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error hp _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth, Z_nat_N by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (LR_KINDS m d _ _ LBL _ LR IN) as (KD & KI & K0 & _ & KR & KZ).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KRg _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]).
    rewrite pws_pword by (rewrite Z_nat_N by lia; lia). unfold pword. rewrite Z_nat_N by lia. rewrite (nth_error_nth _ _ _ E). reflexivity.
  Qed.

  (** re-packaging after a fragment that touched V / the stack only but CHANGED the handle table: the library representation of the
      new D-state is supplied at the OLD memory (the caller files/clears by the laws), the lemma frames it *)
  Lemma minvc_reframe_h : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    librep m d' (pws c') LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    pactx_ok F -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) (ac_sp F + 1168) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' LA LBL errv V REL WF CH SCR HP LR' AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX
           AOK BAND' MU WM WB MI' ST' V' REL' WF' EAR EA ET EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d' (pws c') LA LBL LR'); [| unfold arena_blocks_of; rewrite EA; exact (arena_chain_blocks_of _ _ _ _ CH)].
             intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** ... and no occupied slot's WORD is the fresh block's payload word ([hput_siteP]'s HW premise, LibRepU revision            
      the filed word must differ from every other occupied slot's): each occupied word lies in an older arena block *)
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Lemma grow_words_outside : forall st L m (d : DS) c LA LBL p A t,
    librep m d (pws c) LA LBL -> RHEAP st (L ++ ((p, A, t) :: LA) ++ LBL) m -> 0 < t ->
    forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> A + 16.
  Proof.
    intros st L m d c LA LBL p A t LR HP T0 j Hj Hn EW.
    assert (INB : exists pv Av tv, In (pv, Av, tv) (lib_arena LA) /\ Av + 16 <= nthN j (pws c) 0 <= Av + tv).
    { destruct (h_p (nthN j (d_h d) h_empty)) as [o|] eqn:Ho; [| exfalso; exact (Hn eq_refl)].
      destruct o as [bs|bs|z ds|z st0].
      - destruct (LR_BYTES m d (pws c) LA LBL j (ZO_raw bs) bs LR Hj Ho (or_introl eq_refl)) as (_ & _ & pv & Av & tv & IN & E & R).
        exists pv, Av, tv. split; [exact IN| unfold zlength in R; lia].
      - destruct (LR_BYTES m d (pws c) LA LBL j (ZO_zbuf bs) bs LR Hj Ho (or_intror eq_refl)) as (_ & _ & pv & Av & tv & IN & E & R).
        exists pv, Av, tv. split; [exact IN| unfold zlength in R; lia].
      - destruct (LR_ZSTRM m d (pws c) LA LBL j _ LR Hj Ho eq_refl) as (pv & Av & tv & IN & LO & HI). exists pv, Av, tv. split; [exact IN| lia].
      - destruct (LR_ZSTRM m d (pws c) LA LBL j _ LR Hj Ho eq_refl) as (pv & Av & tv & IN & LO & HI). exists pv, Av, tv. split; [exact IN| lia]. }
    destruct INB as (pv & Av & tv & INv & R).
    apply In_lib_arena in INv.
    assert (INvL : In (pv, Av, tv) (L ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact INv).
    assert (INhL : In (p, A, t) (L ++ ((p, A, t) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    assert (NE : blk_id (p, A, t) <> blk_id (pv, Av, tv)).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. intros E.
      rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|xx l NI ND']; subst.
      apply NI. rewrite E. rewrite map_app. apply in_or_app. left. apply in_map. exact INv. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INhL INvL NE) as DJ. cbn in DJ.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INhL) as (_ & _ & R3h & _). cbn in R3h. lia.
  Qed.

  (** the new handle entry *)
  Definition hput_e (kind : Z) (o : DslZlib.zobj) (n : Z) : handle DslZlib.zobj := {| h_kind := kind; h_p := Some o; h_n := n |}.

  Definition hputP_post (F : actxP) (d : DS) (m : mem) (sp : Z) (frame : list cell) (kind : Z) (o : DslZlib.zobj) (n : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : N * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(slot, d') := r in
      exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (dk : DS) (c' : vmc),
        ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR' (ret_pc x1) fc' None m' (seg_rom psegs)
        /\ frm0 fc' /\ MINVC F d' st' m' c' /\ rw_cells psegs m' sp frame /\ presP F (winVP F) m m'
        /\ slot = Z.to_N (fst (u8D d) mod 16)
        /\ kill_frame (hclr slot (snd (u8D d))) dk /\ dinv dk
        /\ d' = sd_h dk (set_nthN slot (d_h dk) (hput_e kind o n)) /\ dinv d'.

  (* ------------------------------------------------------------------ *)
  (** *** route X on P (          , LUX_SLOT_TFP_P; A_sites' twin): the arena list by its chain, kept by a destructor and by a
      note / report, so the file law's          list is the tail of the list hput files over *)
  (* ------------------------------------------------------------------ *)
  Lemma rw_cells_C8_eqX : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
  Proof.
    intros m A x y R1 R2.
    pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
    cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
    assert (E : le8 x = le8 y).
    { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
      destruct (Nat.lt_ge_cases i 8) as [LT|GE].
      - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
      - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
    rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
  Qed.
  Lemma arena_chain_uniqX : forall m head ar LA1 LA2,
    arena_chain psegs m head ar LA1 -> arena_chain psegs m head ar LA2 -> LA1 = LA2.
  Proof.
    intros m head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b1 A1] s1] LA1] [|[[b2 A2] s2] LA2] H1 H2;
      cbn in H1, H2; try contradiction; try reflexivity.
    destruct H1 as (-> & -> & -> & P1 & T1 & n1 & R1 & C1). destruct H2 as (-> & -> & E3 & P2 & T2 & n2 & R2 & C2). subst A2.
    assert (E : n1 = n2).
    { pose proof (proj1 (proj1 (rw_cells_app psegs _ _ [_] _) R1)) as R1'. pose proof (proj1 (proj1 (rw_cells_app psegs _ _ [_] _) R2)) as R2'.
      pose proof (rw_cells_C8_eqX _ _ _ _ R1' R2') as EW. apply (f_equal bv_unsigned) in EW.
      assert (RN : forall n LA, arena_chain psegs m n ar LA -> 0 <= n < 2^64).
      { intros n [|[[b0 A0] s0] LA0] HC; destruct ar as [|[b' t'] ar']; cbn in HC; try contradiction; [lia|].
        destruct HC as (_ & _ & -> & PA & _ & nx & RX & _). pose proof (rw_cells_bound _ _ _ _ RX) as RB. cbn in RB. lia. }
      pose proof (RN _ _ C1) as Q1. pose proof (RN _ _ C2) as Q2. rewrite !unsigned_lit in EW by lia. exact EW. }
    subst n2. f_equal. exact (IH _ _ _ C1 C2).
  Qed.
  Lemma arena_chain_hdr_keepX : forall m m' head ar LA,
    (forall b a, In b LA -> 16 <= blk_size b -> blk_addr b <= a < blk_addr b + 16 -> m' (wa a) = m (wa a)) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - eapply LibRepP.rw_cells_agree; [exact RC|]. intros a Ha. apply (K (b, A, t) a); [left; reflexivity| cbn [blk_size snd]; lia|].
      cbn [blk_addr fst snd]. cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. lia.
    - apply IH; [| exact CH']. intros b0 a Hb. apply K. right. exact Hb.
  Qed.
  Lemma arena_after_killX : forall st L m m' head ar LA LA2 (pv : Z) (p : bptr) (Av tv : Z),
    RHEAP st L m -> (forall b, In b LA -> In b L) -> arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA2 ->
    presA LA pv m m' -> In (p, Av, tv) LA -> Av + 16 <= pv -> pv + 112 <= Av + tv -> LA2 = LA.
  Proof.
    intros st L m m' head ar LA LA2 pv p Av tv HP SUB CH CH2 PA Hv V1 V2.
    symmetry. apply (arena_chain_uniqX m' head ar LA LA2); [| exact CH2].
    apply (arena_chain_hdr_keepX m m' head ar LA); [| exact CH].
    intros b a Hb Hsz Ra. apply PA; [exists b; split; [exact Hb| lia]|].
    intros Rv. destruct (Z.eq_dec (blk_addr b) Av) as [EA|NA]; [lia|].
    assert (NEb : b <> (p, Av, tv)) by (intros ->; apply NA; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    pose proof (LibRepP.ids_apart_vals L b (p, Av, tv) NDH (SUB b Hb) (SUB _ Hv) NEb) as NEid.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (SUB b Hb) (SUB _ Hv) NEid) as DJ.
    cbn [blk_addr blk_size fst snd] in DJ. lia.
  Qed.
  (*         Orig/ edition: the note's window is A_noteGO's noteW_G at the call sp (the patched PA_note.noteW_A, a
     frame-bound window of the dsl_step frame, is not in the original's PA_note) *)
  Lemma arena_chain_noteWX : forall F st L mh m m' head ar LA (sp : Z),
    pactx_ok F -> RHEAP st L mh -> (forall b, In b LA -> In b L) -> sp <= ac_sp F ->
    munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.A_noteGO.noteW_G F sp) m m' -> wmono psegs m m' ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros F st L mh m m' head ar LA sp AOK HP SUB SPF MU WM CH. apply (arena_chain_keep m m' head ar LA); [| exact CH].
    intros b A0 cs Hb B1 B2 RW. eapply rw_cells_transport; [exact RW| exact MU| exact WM|].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB b Hb)) as (R1 & R2 & R3 & R4 & R5).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.A_noteGO.noteW_G. cbn [disjoint_from fst snd]. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. lia.
  Qed.

  (**             (    helper split): the kind of the slot dsl_hput's choice byte selects, as ONE name, so lia sees an atom
      (the helpers' victim-case premises are stated with it) *)
  Definition hput_victim (d : DS) : Z := h_kind (nthN (Z.to_N (fst (u8D d) mod 16)) (d_h d) h_empty).

  Lemma hput_siteP_def : forall F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (bs : list Z) (pb : bptr) (tsz : Z) (ar : list (bptr * Z))
      (LAg : list block) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list block)
      (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
    d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
    bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
    (forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
        ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
    (* LibRepU revision             the head is not a scratch block, and no occupied slot holds its payload word
       (callers: grow_words_outside at the dsl_zalloc that granted the head) *)
    (4 <= length ar)%nat ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
    (* route X on P (          , LUX_SLOT_TFP_P): the arena list by its chain, and the library before the head's grant
       (callers: their entry, before dsl_zalloc) at the same table *)
    arena_chain psegs m (mv_arena c) (d_arena d) LAg -> librep m0 d0 ps0 (tl LAg) LBL0 -> d_t d0 = d_t d ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    hput_victim d = 3 ->   (*                  helper split, the victim case *)
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLD kind (Some o) (zlength bs) d) st
      (hputP_post F d m sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 520)) (wz kind) (wz (mv_arena c + 16)) (wz (zlength bs)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI DINV FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW CHg LR0 ET0 RA2 FRM0 SEL0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ELAg : LAg = LA) by exact (arena_chain_uniqX _ _ _ _ _ CHg CH). subst LAg.   (* route X on P *)
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, KILL_STACK_P, P_V_OFF in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (cells_size frame) as dummy. clear dummy.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FB0.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    (* the chain's head is the block holding the bytes *)
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
    rewrite EA in PBS, HV, HW |- *.
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
    assert (LEN4 : (4 <= length ((pb, A, tsz) :: LA'))%nat) by (rewrite ELA, length_app; cbn; lia).
    pose proof (head_in_lib_arena (pb, A, tsz) LA' LEN4) as INHD.
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    pose proof (head_in_pay_arena (pb, A, tsz) LA' LEN5) as INHDP.
    assert (INL : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (B1 & B2 & B3 & B4 & B5). cbn [blk_addr blk_size fst snd] in B1, B2, B3, B4, B5.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    (* route X on P (          ): the payload is fresh: apart from dsl.c's statics and the older non-scratch arena (RHEAP) *)
    cbn [tl] in LR0.
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA') a).
    { intros a Ha. assert (Ra : blk_addr (pb, A, tsz) <= a < blk_addr (pb, A, tsz) + blk_size (pb, A, tsz)) by (cbn; clear -Ha TSZ ZL; lia).
      split; [exact (LibRepP.rheap_not_statics _ _ _ _ a HP INL Ra)|].
      intros (b & Hb & Rb). pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
      assert (INb : In b (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply LibRepP.lib_arena_sub; exact Hb).
      assert (NEid : blk_id (pb, A, tsz) <> blk_id b)
        by (apply (LibRepP.ids_apart_parts (ac_lb F) [(pb, A, tsz)] (LA' ++ LBL)); [exact NDH| left; reflexivity|
                                                                                 apply in_or_app; left; apply LibRepP.lib_arena_sub; exact Hb]).
      exact (LibRepP.rheap_apart _ _ _ _ _ a HP INL INb NEid Ra Rb). }
    (* the model: slot *)
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* the slot's current entry *)
    destruct (slot_factsA F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR ltac:(lia)) as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    assert (KSEL : kd = 3) by (rewrite EKD; unfold hput_victim in SEL0; first [exact SEL0| rewrite EU in SEL0; exact SEL0]). clear SEL0.
    (* common facts *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }
    set (enew := hput_e kind o (zlength bs)).
    assert (PRW : presP F (fun _ => False) m m -> True) by (intros; exact I). clear PRW.
    (* [comment removed for export] *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine: pf's dsl_hput segment *)
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    eapply P_dsl_hput_seg with (lo := ac_lo F) (k0 := kd) (p0 := p0) (n0 := n0).   (*                 , one sentence per side goal, descending goal numbers *)
    17: unfold P_hput_slot; rewrite <- UB; exact NTH.
    16: exact STlo.
    15: exact MEMI.
    14: exact PAY.
    13: exact V.
    12: exact x14.
    11: exact x14.
    10: exact x14.
    9: lia.
    8: exact SP16.
    7: rewrite E1, E2; unfold zlength in *; lia.
    6: lia.
    5: lia.
    4: unfold zu64, zlength in *; lia.
    3: unfold zu64; lia.
    1: exact PRE.
    { destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia. }
    - (*                  helper split, not this helper's victim case *)
      intros NK3; exfalso; exact (NK3 KSEL).
    - (* ===== the victim is a deflate stream: deflateEnd through the kill premise ===== *)
      clear KSEL.   (*              the branch runs in its pre-split context *)
      intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM. apply evt_done.
      unfold P_hput_v1, P_hput_slot in V', MU, FRh |- *. rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hclear_list (mv_h c) (Z.to_nat slotZ))) in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_DEF in EK; lia)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* frames at m' and the full stack *)
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -48) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegs m' (ac_lo F) sp frame X FRM' ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WB : wbelow [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 192 + 24 * slotZ, ac_sp F + 520 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1168))
        by (clear - ALO SPLO FSZ SLR; unfold ARM_STACK_P, KILL_STACK_P in *; unfold wbelow; repeat constructor; cbn; lia).   (*                 , lia on the four bounds only *)
      (* the destructor's PRE *)
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvPKc librep hp F (Z.to_N slotZ) p0 d1 st m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvKc_reframeA librep hp LR_FRAME LR_VM F d d1 (Z.to_N slotZ) p0 st m m' _ c cK ((pb, A, tsz) :: LA') LBL errv).   (*                 , the try-first list in separate sentences *)
          all: try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK].
          all: try first [exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK| exact WF1| exact PWSK| rewrite <- E1; exact PAY| exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN].
          all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF; repeat split; try exact I; first [clear - ALO SPLO FSZ SLR; lia| lia]).
        subst cK. vmcbn. reflexivity. }
      pose proof (AM_KILL_DEF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtP in KSt.
      unfold P_hclear.P_DEFLATE_END, ArmStmtP.P_DEFLATE_END in *.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1| unfold ARM_STACK_P, KILL_STACK_P; rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; clear -SP16; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| unfold P_HPUT_RET; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM0]. }
      cbv beta. intros [[] dk] st2 ms2 PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite (unsigned_lit (sp + -48)) in STK2 by lia.
      unfold P_HPUT_RET. rewrite (ret_pc_even (addr! (AddrP.f_dsl_hput + 0x64))) by (cbn; lia).
      pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      destruct (stk_split _ _ _ (sp + -48) _ ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia| cbn [cells_size csize Nat.add]].
        destruct (stk_split _ _ _ (sp + -48 + Z.of_nat 48) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split _ _ _ sp _ ST2hi ltac:(lia)) as [_ X]. exact X. }
      (* dk's shape *)
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1 /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (WFK : vmc_wf cK).
      { subst cK. apply set_h_wf; [apply u8_wf; [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X]| rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]| apply hclear_list_wf; exact (wf_h _ WFC)]. }
      (* the tail of dsl_hput: the slot stores *)
      apply implM_prefix'. fold P_HPUT_RET.
      eapply evt_cut.
      { eapply (P_dsl_hput_tail sp (ac_sp F + 520) cK slotZ kind (A + 16) (zlength bs) (ac_lo F) m2 FR2 fc2).   (*                 , one sentence per side goal *)
        - exact V2.
        - exact WFK.
        - clear -A16; Z.div_mod_to_equations; lia.
        - lia.
        - unfold VSIZE; lia.
        - exact MEMI2.
        - lia.
        - destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia.
        - unfold zu64; lia.
        - unfold zu64, zlength in *; lia.
        - exact ST2lo.
        - lia.
        - lia.
        - lia.
        - lia.
        - exact FRh2.
      }
      cbv beta. intros ms3 PT. unfold P_hput_tail_post in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply evt_done. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind. apply implMD_ret. apply evt_done.
      (* the post *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, A + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat) by (subst cK; vmcbn; rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (A + 16)).
      { subst c3. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia). reflexivity. }
      assert (FRM3 : rw_cells psegs m3 sp frame) by (eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3| cbn; lia]).
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m3 (ac_lo F) sp frame ST3 FRM3 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB3 : wbelow [(ac_sp F + 520 + 192 + 24 * slotZ, ac_sp F + 520 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1168))
        by (clear - ALO SPLO FSZ SLR; unfold ARM_STACK_P, KILL_STACK_P in *; unfold wbelow; repeat constructor; cbn; lia).   (*                 , lia on the four bounds only *)
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_h; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nth; [exact (vw_h _ (di_wf _ DINV2))|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nth; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nth; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb; destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N by (subst cK; vmcbn; rewrite ?hclear_list_length; rewrite ?HL16; lia).
        apply hs_rel_put; [assumption| subst cK; vmcbn; rewrite hclear_list_length; rewrite ?HL16; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      (* the copied bytes survived the destructor *)
      assert (PBS2 : bytes_at psegs m2 (A + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (A + 16) (to_bytes bs)) by (eapply bytes_at_transport; [exact PBS| exact MU| rewrite to_bytes_length; cbn; unfold zlength in *; lia]).
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        rewrite to_bytes_length in Hi.
        assert (EQa : m2 (wa (A + 16 + Z.of_nat i)) = m' (wa (A + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| cbn; unfold zlength in *; lia].
          - (* the victim z_stream [p0, p0+112) is in another block *)
            destruct (LR_ZSTRM m d (pws c) ((pb, A, tsz) :: LA') LBL (Z.to_N slotZ) (ZO_def z ds) LR ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as (pv' & Av & tv & INv & LOv & HIv).
            rewrite <- EP0 in LOv, HIv.
            pose proof (HV (Z.to_N slotZ) (ZO_def z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            apply In_lib_arena in INv.
            destruct INv as [Ehd|INv'].
            + injection Ehd as E1' E2' E3'. subst. exfalso. apply NIN. unfold zlength in *. lia.
            + assert (INvL : In (pv', Av, tv) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact INv').
              assert (NE : blk_id (pb, A, tsz) <> blk_id (pv', Av, tv)).
              { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. intros E.
                rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|xx l NI ND']; subst.
                apply NI. rewrite E. rewrite map_app. apply in_or_app. left. apply in_map. exact INv'. }
              pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INL INvL NE) as DJ. cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
      (* route X on P (          ): the destructor kept the arena list (it wrote only its victim's z_stream, the chain lives in
         the blocks' headers) *)
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
        rewrite <- EP0 in Vz1, Vz2.
        destruct MKc as (errvz & _ & _ & _ & _ & CHz & _ & HPz & _).
        pose proof CH2 as CH2z. rewrite DKA in CH2z.
        apply (arena_after_killX st _ m' m2 (mv_arena cK) (d_arena d1) ((pb, A, tsz) :: LA') LA2 p0 pvz Avz tvz HPz);
          [intros bz Hbz; apply in_or_app; right; apply in_or_app; left; exact Hbz| exact CHz| exact CH2z| exact PA2
          | apply LibRepP.lib_arena_sub; exact Hvz| lia| lia]. }
      (* the chain at m2 starts with the same block *)
      pose proof CH2 as CH2'. rewrite DKA, KA, DAR in CH2'. replace (mv_arena cK) with A in CH2' by (subst cK; vmcbn; symmetry; exact EA).
      destruct LA2 as [|[[pb2 A2'] tsz2] LA2']; [cbn in CH2'; contradiction|].
      cbn [arena_chain] in CH2'. destruct CH2' as (Epb2 & Etsz2 & EA2 & _). subst pb2 tsz2 A2'.
      assert (E2' : LA2' = LA') by (inversion ELAK; reflexivity).
      pose proof SCR2 as (_ & _ & _ & _ & LA02 & q1 & q2 & q3 & q4 & A1' & A2'' & A3' & A4' & j1' & j2' & j3' & ELA2 & _).
      assert (LEN42 : (4 <= length ((pb, A, tsz) :: LA2'))%nat) by (rewrite ELA2, length_app; cbn; lia).
      pose proof (head_in_lib_arena (pb, A, tsz) LA2' LEN42) as INHD2.
      assert (LEN52 : (5 <= length ((pb, A, tsz) :: LA2'))%nat).
      { pose proof CH2 as CHL. apply arena_chain_length in CHL. rewrite CHL, DKA, KA, DAR. cbn [length]. lia. }
      pose proof (head_in_pay_arena (pb, A, tsz) LA2' LEN52) as INHDP2.
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA2') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (A + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_same; rewrite Z_nat_N, KH, DHL by lia; lia) KO ltac:(lia) PBS2 _ _
                 m0 d0 ps0 LA2' LBL0 (pb, A, tsz) ltac:(rewrite E2'; exact LR0) (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl
                 ltac:(rewrite E2'; exact FRESH)).   (* route X: the          *)
        - exists pb, A, tsz. split; [exact INHDP2|]. split; [reflexivity| exact TSZ].
        - intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_other in Hn by exact NEj.
          apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_other by exact NEj. exact E. }
      assert (MC3 : MINVC F d3 st2 m3 c3).
      { eapply (minvc_reframe_h F dk d3 st2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA2') LBL2 errv2).   (*                 , the try-first list in separate sentences *)
          all: try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LRF3| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'].
          all: try first [exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact MU3| exact WM3| exact WB3| exact MI3| exact STF3| exact V3| exact REL3| exact WF3].
          all: try (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF; repeat split; try exact I; first [clear - ALO SPLO FSZ SLR; lia| lia]).
        all: subst d3 c3; vmcbn; dvcbn; try reflexivity; try assumption. }
      unfold hputP_post.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split. { eapply presP_trans; [| eapply presP_trans].
               - eapply (presP_arm F st ((pb, A, tsz) :: LA') LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil.
               - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclient in HCl |- *. destruct HCl as [[H1 H2]|HCl]; [left; split; [exact H1| intros []]| right; exact HCl].
               - eapply (presP_arm F st2 ((pb, A, tsz) :: LA2') LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| exact DINV3].
    - (*                  helper split, not this helper's victim case *)
      intros EK; exfalso; rewrite KSEL in EK; first [discriminate| lia].

  Qed.

  Lemma hput_siteP_inf : forall F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (bs : list Z) (pb : bptr) (tsz : Z) (ar : list (bptr * Z))
      (LAg : list block) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list block)
      (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
    d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
    bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
    (forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
        ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
    (* LibRepU revision             the head is not a scratch block, and no occupied slot holds its payload word
       (callers: grow_words_outside at the dsl_zalloc that granted the head) *)
    (4 <= length ar)%nat ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
    (* route X on P (          , LUX_SLOT_TFP_P): the arena list by its chain, and the library before the head's grant
       (callers: their entry, before dsl_zalloc) at the same table *)
    arena_chain psegs m (mv_arena c) (d_arena d) LAg -> librep m0 d0 ps0 (tl LAg) LBL0 -> d_t d0 = d_t d ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    hput_victim d = 4 ->   (*                  helper split, the victim case *)
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLD kind (Some o) (zlength bs) d) st
      (hputP_post F d m sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 520)) (wz kind) (wz (mv_arena c + 16)) (wz (zlength bs)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI DINV FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW CHg LR0 ET0 RA2 FRM0 SEL0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ELAg : LAg = LA) by exact (arena_chain_uniqX _ _ _ _ _ CHg CH). subst LAg.   (* route X on P *)
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, KILL_STACK_P, P_V_OFF in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (cells_size frame) as dummy. clear dummy.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FB0.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    (* the chain's head is the block holding the bytes *)
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
    rewrite EA in PBS, HV, HW |- *.
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
    assert (LEN4 : (4 <= length ((pb, A, tsz) :: LA'))%nat) by (rewrite ELA, length_app; cbn; lia).
    pose proof (head_in_lib_arena (pb, A, tsz) LA' LEN4) as INHD.
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    pose proof (head_in_pay_arena (pb, A, tsz) LA' LEN5) as INHDP.
    assert (INL : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (B1 & B2 & B3 & B4 & B5). cbn [blk_addr blk_size fst snd] in B1, B2, B3, B4, B5.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    (* route X on P (          ): the payload is fresh: apart from dsl.c's statics and the older non-scratch arena (RHEAP) *)
    cbn [tl] in LR0.
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA') a).
    { intros a Ha. assert (Ra : blk_addr (pb, A, tsz) <= a < blk_addr (pb, A, tsz) + blk_size (pb, A, tsz)) by (cbn; clear -Ha TSZ ZL; lia).
      split; [exact (LibRepP.rheap_not_statics _ _ _ _ a HP INL Ra)|].
      intros (b & Hb & Rb). pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
      assert (INb : In b (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply LibRepP.lib_arena_sub; exact Hb).
      assert (NEid : blk_id (pb, A, tsz) <> blk_id b)
        by (apply (LibRepP.ids_apart_parts (ac_lb F) [(pb, A, tsz)] (LA' ++ LBL)); [exact NDH| left; reflexivity|
                                                                                 apply in_or_app; left; apply LibRepP.lib_arena_sub; exact Hb]).
      exact (LibRepP.rheap_apart _ _ _ _ _ a HP INL INb NEid Ra Rb). }
    (* the model: slot *)
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* the slot's current entry *)
    destruct (slot_factsA F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR ltac:(lia)) as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    assert (KSEL : kd = 4) by (rewrite EKD; unfold hput_victim in SEL0; first [exact SEL0| rewrite EU in SEL0; exact SEL0]). clear SEL0.
    (* common facts *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }
    set (enew := hput_e kind o (zlength bs)).
    assert (PRW : presP F (fun _ => False) m m -> True) by (intros; exact I). clear PRW.
    (* [comment removed for export] *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine: pf's dsl_hput segment *)
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    eapply P_dsl_hput_seg with (lo := ac_lo F) (k0 := kd) (p0 := p0) (n0 := n0).   (*                 , one sentence per side goal, descending goal numbers *)
    17: unfold P_hput_slot; rewrite <- UB; exact NTH.
    16: exact STlo.
    15: exact MEMI.
    14: exact PAY.
    13: exact V.
    12: exact x14.
    11: exact x14.
    10: exact x14.
    9: lia.
    8: exact SP16.
    7: rewrite E1, E2; unfold zlength in *; lia.
    6: lia.
    5: lia.
    4: unfold zu64, zlength in *; lia.
    3: unfold zu64; lia.
    1: exact PRE.
    { destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia. }
    - (*                  helper split, not this helper's victim case *)
      intros NK3 NK4; exfalso; exact (NK4 KSEL).
    - (*                  helper split, not this helper's victim case *)
      intros EK; exfalso; rewrite KSEL in EK; first [discriminate| lia].
    - (* ===== the victim is a inflate stream: inflateEnd through the kill premise ===== *)
      clear KSEL.   (*              the branch runs in its pre-split context *)
      intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM. apply evt_done.
      unfold P_hput_v1, P_hput_slot in V', MU, FRh |- *. rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hclear_list (mv_h c) (Z.to_nat slotZ))) in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_INF in EK; lia)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind.
      destruct (proj1 KI EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      (* frames at m' and the full stack *)
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -48) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegs m' (ac_lo F) sp frame X FRM' ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WB : wbelow [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 192 + 24 * slotZ, ac_sp F + 520 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1168))
        by (clear - ALO SPLO FSZ SLR; unfold ARM_STACK_P, KILL_STACK_P in *; unfold wbelow; repeat constructor; cbn; lia).   (*                 , lia on the four bounds only *)
      (* the destructor's PRE *)
      assert (RELK : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvPKc librep hp F (Z.to_N slotZ) p0 d1 st m' cK ((pb, A, tsz) :: LA') LBL).
      { eapply (minvKc_reframeA librep hp LR_FRAME LR_VM F d d1 (Z.to_N slotZ) p0 st m m' _ c cK ((pb, A, tsz) :: LA') LBL errv).   (*                 , the try-first list in separate sentences *)
          all: try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK].
          all: try first [exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK| exact WF1| exact PWSK| rewrite <- E1; exact PAY| exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN].
          all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF; repeat split; try exact I; first [clear - ALO SPLO FSZ SLR; lia| lia]).
        subst cK. vmcbn. reflexivity. }
      pose proof (AM_KILL_INF F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtP in KSt.
      unfold P_hclear.P_INFLATE_END, ArmStmtP.P_INFLATE_END in *.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1| unfold ARM_STACK_P, KILL_STACK_P; rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; clear -SP16; Z.div_mod_to_equations; lia
                          | reflexivity| reflexivity| unfold P_HPUT_RET; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM0]. }
      cbv beta. intros [[] dk] st2 ms2 PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite (unsigned_lit (sp + -48)) in STK2 by lia.
      unfold P_HPUT_RET. rewrite (ret_pc_even (addr! (AddrP.f_dsl_hput + 0x64))) by (cbn; lia).
      pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      destruct (stk_split _ _ _ (sp + -48) _ ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia| cbn [cells_size csize Nat.add]].
        destruct (stk_split _ _ _ (sp + -48 + Z.of_nat 48) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split _ _ _ sp _ ST2hi ltac:(lia)) as [_ X]. exact X. }
      (* dk's shape *)
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; unfold hclr; destruct d1; reflexivity).
      assert (DKA : d_arena dk = d_arena d1 /\ d_t dk = d_t d1 /\ d_prog dk = d_prog d1 /\ d_cfg dk = d_cfg d1 /\ d_sched32 dk = d_sched32 d1 /\ d_alloc_n dk = d_alloc_n d1).
      { rewrite EDK. unfold hclr. destruct d1; cbn; repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (WFK : vmc_wf cK).
      { subst cK. apply set_h_wf; [apply u8_wf; [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X]| rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]| apply hclear_list_wf; exact (wf_h _ WFC)]. }
      (* the tail of dsl_hput: the slot stores *)
      apply implM_prefix'. fold P_HPUT_RET.
      eapply evt_cut.
      { eapply (P_dsl_hput_tail sp (ac_sp F + 520) cK slotZ kind (A + 16) (zlength bs) (ac_lo F) m2 FR2 fc2).   (*                 , one sentence per side goal *)
        - exact V2.
        - exact WFK.
        - clear -A16; Z.div_mod_to_equations; lia.
        - lia.
        - unfold VSIZE; lia.
        - exact MEMI2.
        - lia.
        - destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia.
        - unfold zu64; lia.
        - unfold zu64, zlength in *; lia.
        - exact ST2lo.
        - lia.
        - lia.
        - lia.
        - lia.
        - exact FRh2.
      }
      cbv beta. intros ms3 PT. unfold P_hput_tail_post in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply evt_done. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind. apply implMD_ret. apply evt_done.
      (* the post *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, A + 16, zlength bs))) in *.
      set (d3 := sd_h dk (set_nthN (Z.to_N slotZ) (d_h dk) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})).
      assert (HLK : length (mv_h cK) = 16%nat) by (subst cK; vmcbn; rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) (A + 16)).
      { subst c3. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia). reflexivity. }
      assert (FRM3 : rw_cells psegs m3 sp frame) by (eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3| cbn; lia]).
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m3 (ac_lo F) sp frame ST3 FRM3 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB3 : wbelow [(ac_sp F + 520 + 192 + 24 * slotZ, ac_sp F + 520 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1168))
        by (clear - ALO SPLO FSZ SLR; unfold ARM_STACK_P, KILL_STACK_P in *; unfold wbelow; repeat constructor; cbn; lia).   (*                 , lia on the four bounds only *)
      assert (DHLK : length (d_h dk) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_h; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nth; [exact (vw_h _ (di_wf _ DINV2))|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nth; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nth; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb; destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst d3 c3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N by (subst cK; vmcbn; rewrite ?hclear_list_length; rewrite ?HL16; lia).
        apply hs_rel_put; [assumption| subst cK; vmcbn; rewrite hclear_list_length; rewrite ?HL16; lia|]. unfold h_rel. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      (* the copied bytes survived the destructor *)
      assert (PBS2 : bytes_at psegs m2 (A + 16) (to_bytes bs)).
      { assert (PBS1 : bytes_at psegs m' (A + 16) (to_bytes bs)) by (eapply bytes_at_transport; [exact PBS| exact MU| rewrite to_bytes_length; cbn; unfold zlength in *; lia]).
        destruct PBS1 as (Q0 & Q1' & QB). split; [exact Q0|]. split; [exact Q1'|]. intros i Hi. rewrite <- (QB i Hi). unfold mrd.
        rewrite to_bytes_length in Hi.
        assert (EQa : m2 (wa (A + 16 + Z.of_nat i)) = m' (wa (A + 16 + Z.of_nat i))).
        { apply PA2.
          - exists (pb, A, tsz). split; [left; reflexivity| cbn; unfold zlength in *; lia].
          - (* the victim z_stream [p0, p0+112) is in another block *)
            destruct (LR_ZSTRM m d (pws c) ((pb, A, tsz) :: LA') LBL (Z.to_N slotZ) (ZO_inf z ds) LR ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as (pv' & Av & tv & INv & LOv & HIv).
            rewrite <- EP0 in LOv, HIv.
            pose proof (HV (Z.to_N slotZ) (ZO_inf z ds) ltac:(lia) ltac:(fold e0; exact EP) eq_refl) as NIN. rewrite <- EP0 in NIN.
            apply In_lib_arena in INv.
            destruct INv as [Ehd|INv'].
            + injection Ehd as E1' E2' E3'. subst. exfalso. apply NIN. unfold zlength in *. lia.
            + assert (INvL : In (pv', Av, tv) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact INv').
              assert (NE : blk_id (pb, A, tsz) <> blk_id (pv', Av, tv)).
              { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. intros E.
                rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|xx l NI ND']; subst.
                apply NI. rewrite E. rewrite map_app. apply in_or_app. left. apply in_map. exact INv'. }
              pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP INL INvL NE) as DJ. cbn in DJ. unfold zlength in *. lia. }
        rewrite EQa. reflexivity. }
      (* route X on P (          ): the destructor kept the arena list (it wrote only its victim's z_stream, the chain lives in
         the blocks' headers) *)
      assert (ELAK : LA2 = (pb, A, tsz) :: LA').
      { destruct (LR_ZSTRM m d (pws c) _ LBL (Z.to_N slotZ) _ LR ltac:(lia) EP eq_refl) as (pvz & Avz & tvz & Hvz & Vz1 & Vz2).
        rewrite <- EP0 in Vz1, Vz2.
        destruct MKc as (errvz & _ & _ & _ & _ & CHz & _ & HPz & _).
        pose proof CH2 as CH2z. rewrite DKA in CH2z.
        apply (arena_after_killX st _ m' m2 (mv_arena cK) (d_arena d1) ((pb, A, tsz) :: LA') LA2 p0 pvz Avz tvz HPz);
          [intros bz Hbz; apply in_or_app; right; apply in_or_app; left; exact Hbz| exact CHz| exact CH2z| exact PA2
          | apply LibRepP.lib_arena_sub; exact Hvz| lia| lia]. }
      (* the chain at m2 starts with the same block *)
      pose proof CH2 as CH2'. rewrite DKA, KA, DAR in CH2'. replace (mv_arena cK) with A in CH2' by (subst cK; vmcbn; symmetry; exact EA).
      destruct LA2 as [|[[pb2 A2'] tsz2] LA2']; [cbn in CH2'; contradiction|].
      cbn [arena_chain] in CH2'. destruct CH2' as (Epb2 & Etsz2 & EA2 & _). subst pb2 tsz2 A2'.
      assert (E2' : LA2' = LA') by (inversion ELAK; reflexivity).
      pose proof SCR2 as (_ & _ & _ & _ & LA02 & q1 & q2 & q3 & q4 & A1' & A2'' & A3' & A4' & j1' & j2' & j3' & ELA2 & _).
      assert (LEN42 : (4 <= length ((pb, A, tsz) :: LA2'))%nat) by (rewrite ELA2, length_app; cbn; lia).
      pose proof (head_in_lib_arena (pb, A, tsz) LA2' LEN42) as INHD2.
      assert (LEN52 : (5 <= length ((pb, A, tsz) :: LA2'))%nat).
      { pose proof CH2 as CHL. apply arena_chain_length in CHL. rewrite CHL, DKA, KA, DAR. cbn [length]. lia. }
      pose proof (head_in_pay_arena (pb, A, tsz) LA2' LEN52) as INHDP2.
      assert (LRF3 : librep m2 d3 (pws c3) ((pb, A, tsz) :: LA2') LBL2).
      { rewrite PWS3. subst d3.
        refine (LR_FILE m2 dk (pws cK) _ LBL2 (Z.to_N slotZ) kind o bs (A + 16) LR2 ltac:(lia)
                 ltac:(rewrite DKH; apply nthN_set_nthN_same; rewrite Z_nat_N, KH, DHL by lia; lia) KO ltac:(lia) PBS2 _ _
                 m0 d0 ps0 LA2' LBL0 (pb, A, tsz) ltac:(rewrite E2'; exact LR0) (eq_trans ET0 (eq_sym (eq_trans DKT KT))) eq_refl
                 ltac:(rewrite E2'; exact FRESH)).   (* route X: the          *)
        - exists pb, A, tsz. split; [exact INHDP2|]. split; [reflexivity| exact TSZ].
        - intros j Hj NEj Hn E. rewrite DKH, nthN_set_nthN_other in Hn by exact NEj.
          apply (HW j Hj); [rewrite <- KH; exact Hn|]. rewrite <- PWSK, nthN_set_nthN_other by exact NEj. exact E. }
      assert (MC3 : MINVC F d3 st2 m3 c3).
      { eapply (minvc_reframe_h F dk d3 st2 m2 m3 _ cK c3 ((pb, A, tsz) :: LA2') LBL2 errv2).   (*                 , the try-first list in separate sentences *)
          all: try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LRF3| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'].
          all: try first [exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact MU3| exact WM3| exact WB3| exact MI3| exact STF3| exact V3| exact REL3| exact WF3].
          all: try (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF; repeat split; try exact I; first [clear - ALO SPLO FSZ SLR; lia| lia]).
        all: subst d3 c3; vmcbn; dvcbn; try reflexivity; try assumption. }
      unfold hputP_post.
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split. { eapply presP_trans; [| eapply presP_trans].
               - eapply (presP_arm F st ((pb, A, tsz) :: LA') LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil.
               - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclient in HCl |- *. destruct HCl as [[H1 H2]|HCl]; [left; split; [exact H1| intros []]| right; exact HCl].
               - eapply (presP_arm F st2 ((pb, A, tsz) :: LA2') LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity| exact DINV3].
  Qed.

  Lemma hput_siteP_nod : forall F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (bs : list Z) (pb : bptr) (tsz : Z) (ar : list (bptr * Z))
      (LAg : list block) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list block)
      (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
    d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
    bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
    (forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
        ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
    (* LibRepU revision             the head is not a scratch block, and no occupied slot holds its payload word
       (callers: grow_words_outside at the dsl_zalloc that granted the head) *)
    (4 <= length ar)%nat ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
    (* route X on P (          , LUX_SLOT_TFP_P): the arena list by its chain, and the library before the head's grant
       (callers: their entry, before dsl_zalloc) at the same table *)
    arena_chain psegs m (mv_arena c) (d_arena d) LAg -> librep m0 d0 ps0 (tl LAg) LBL0 -> d_t d0 = d_t d ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    ~ In (hput_victim d) [3; 4] ->   (*                  helper split, the victim case *)
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLD kind (Some o) (zlength bs) d) st
      (hputP_post F d m sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 520)) (wz kind) (wz (mv_arena c + 16)) (wz (zlength bs)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK MI DINV FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW CHg LR0 ET0 RA2 FRM0 SEL0.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ELAg : LAg = LA) by exact (arena_chain_uniqX _ _ _ _ _ CHg CH). subst LAg.   (* route X on P *)
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, KILL_STACK_P, P_V_OFF in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (cells_size frame) as dummy. clear dummy.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FB0.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    (* the chain's head is the block holding the bytes *)
    pose proof CH as CH0. rewrite DAR in CH0. destruct LA as [|[[pb' A] tsz'] LA']; [cbn in CH0; contradiction|].
    cbn [arena_chain] in CH0. destruct CH0 as (Epb & Etsz & EA & AP & TR & next & HC & CH'). subst pb' tsz'.
    rewrite EA in PBS, HV, HW |- *.
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _).
    assert (LEN4 : (4 <= length ((pb, A, tsz) :: LA'))%nat) by (rewrite ELA, length_app; cbn; lia).
    pose proof (head_in_lib_arena (pb, A, tsz) LA' LEN4) as INHD.
    assert (LEN5 : (5 <= length ((pb, A, tsz) :: LA'))%nat).
    { pose proof CH as CHL. apply arena_chain_length in CHL. rewrite CHL, DAR. cbn [length]. lia. }
    pose proof (head_in_pay_arena (pb, A, tsz) LA' LEN5) as INHDP.
    assert (INL : In (pb, A, tsz) (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (B1 & B2 & B3 & B4 & B5). cbn [blk_addr blk_size fst snd] in B1, B2, B3, B4, B5.
    assert (ZL : 0 <= zlength bs) by (unfold zlength; lia).
    (* route X on P (          ): the payload is fresh: apart from dsl.c's statics and the older non-scratch arena (RHEAP) *)
    cbn [tl] in LR0.
    assert (FRESH : forall a, A + 16 <= a < A + 16 + zlength bs ->
              ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA') a).
    { intros a Ha. assert (Ra : blk_addr (pb, A, tsz) <= a < blk_addr (pb, A, tsz) + blk_size (pb, A, tsz)) by (cbn; clear -Ha TSZ ZL; lia).
      split; [exact (LibRepP.rheap_not_statics _ _ _ _ a HP INL Ra)|].
      intros (b & Hb & Rb). pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
      assert (INb : In b (ac_lb F ++ ((pb, A, tsz) :: LA') ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; right; apply LibRepP.lib_arena_sub; exact Hb).
      assert (NEid : blk_id (pb, A, tsz) <> blk_id b)
        by (apply (LibRepP.ids_apart_parts (ac_lb F) [(pb, A, tsz)] (LA' ++ LBL)); [exact NDH| left; reflexivity|
                                                                                 apply in_or_app; left; apply LibRepP.lib_arena_sub; exact Hb]).
      exact (LibRepP.rheap_apart _ _ _ _ _ a HP INL INb NEid Ra Rb). }
    (* the model: slot *)
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* the slot's current entry *)
    destruct (slot_factsA F d c m (pws c) ((pb, A, tsz) :: LA') LBL slotZ REL WF LR ltac:(lia)) as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    assert (KSEL : ~ In kd [3; 4]) by (rewrite EKD; unfold hput_victim in SEL0; first [exact SEL0| rewrite EU in SEL0; exact SEL0]). clear SEL0.
    (* common facts *)
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }
    set (enew := hput_e kind o (zlength bs)).
    assert (PRW : presP F (fun _ => False) m m -> True) by (intros; exact I). clear PRW.
    (* [comment removed for export] *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine: pf's dsl_hput segment *)
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    eapply P_dsl_hput_seg with (lo := ac_lo F) (k0 := kd) (p0 := p0) (n0 := n0).   (*                 , one sentence per side goal, descending goal numbers *)
    17: unfold P_hput_slot; rewrite <- UB; exact NTH.
    16: exact STlo.
    15: exact MEMI.
    14: exact PAY.
    13: exact V.
    12: exact x14.
    11: exact x14.
    10: exact x14.
    9: lia.
    8: exact SP16.
    7: rewrite E1, E2; unfold zlength in *; lia.
    6: lia.
    5: lia.
    4: unfold zu64, zlength in *; lia.
    3: unfold zu64; lia.
    1: exact PRE.
    { destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; lia. }
    - (* ===== no destructor: slot empty, or a kind without one ===== *)
      clear KSEL.   (*              the branch runs in its pre-split context *)
      intros NK3 NK4 m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' MU WM. apply evt_done.
      unfold P_hput_vmc, P_hput_v1, P_hput_slot in V', MU. rewrite <- UB in V', MU. fold slotZ in V', MU.
      (* common facts for the filed state *)
      set (c' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, A + 16, zlength bs))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) (A + 16)).
      { subst c'. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HL16; lia). reflexivity. }
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB : wbelow [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + 520 + 192 + 24 * slotZ, ac_sp F + 520 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1168))
        by (clear - ALO SPLO FSZ SLR; unfold ARM_STACK_P, KILL_STACK_P in *; unfold wbelow; repeat constructor; cbn; lia).   (*                 , lia on the four bounds only *)
      (* the filed D-state (both sub-cases end here) *)
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d').
      { subst d'. apply dinv_set_h; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth, KH. exact DHL.
        - apply Forall_set_nth; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF, zlength in *; lia.
        - apply Forall_set_nth; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_RAW, K_ZBUF; intros; lia.
        - apply Forall_set_nth; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ ->]|[_ ->]]; inversion Eb; subst; exact FB. }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N, KH by (rewrite ?HL16; lia).
        apply hs_rel_put; [rewrite <- KH; assumption| rewrite HL16; lia|]. subst enew. unfold h_rel, hput_e. cbn. repeat split; try lia. apply LR_HP_SOME. lia. }
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      assert (LRF : librep m d' (pws c') ((pb, A, tsz) :: LA') LBL).
      { rewrite PWS'. subst d' enew.
        assert (LR1 : librep m d1 (pws c) ((pb, A, tsz) :: LA') LBL) by (apply (LR_VM m d d1 (pws c) _ LBL LR KH KT KB KA)).
        destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        - (* empty slot: file directly *)
          assert (E0 : nthN (Z.to_N slotZ) (d_h d1) h_empty = h_empty).
          { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [| rewrite <- EKD; exact KZ].
            subst e0. rewrite nthN_nth. apply nth_In. rewrite DHL. lia. }
          refine (LR_FILE m d1 (pws c) _ LBL (Z.to_N slotZ) kind o bs (A + 16) LR1 ltac:(lia) E0 KO ltac:(lia) PBS _ _
                    m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH).   (* route X: the          *)
          + exists pb, A, tsz. split; [exact INHDP|]. split; [reflexivity| exact TSZ].
          + intros j Hj _ Hn. apply (HW j Hj). rewrite <- KH. exact Hn.
        - (* a non-library payload: clear, then file *)
          assert (NLP : lib_payload (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = false).
          { rewrite KH. fold e0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
            - apply NK4. apply (proj2 KI). exists z, st0. reflexivity. }
          pose proof (LR_CLEAR m d1 (pws c) _ LBL (Z.to_N slotZ) LR1 NLP) as LR2.
          pose proof (LR_FILE m (hclr (Z.to_N slotZ) d1) (set_nthN (Z.to_N slotZ) (pws c) 0) _ LBL (Z.to_N slotZ) kind o bs (A + 16) LR2 ltac:(lia)
                        ltac:(unfold hclr; rewrite d_h_sd_h; apply nthN_set_nthN_same; rewrite Z_nat_N, KH, DHL by lia; lia) KO ltac:(lia) PBS
                        ltac:(exists pb, A, tsz; split; [exact INHDP| split; [reflexivity| exact TSZ]])
                        ltac:(intros j Hj NEj Hn; unfold hclr in Hn; rewrite d_h_sd_h, nthN_set_nthN_other in Hn by exact NEj;
                              rewrite nthN_set_nthN_other by exact NEj; apply (HW j Hj); rewrite <- KH; exact Hn)
                        m0 d0 ps0 LA' LBL0 (pb, A, tsz) LR0 (eq_trans ET0 (eq_sym KT)) eq_refl FRESH) as LR3.   (* route X: the          *)
          unfold hclr in LR3. rewrite d_h_sd_h, sd_h_sd_h, !set_nthN_twice in LR3. exact LR3. }
      assert (MC' : MINVC F d' st m' c').
      { eapply (minvc_reframe_h F d d' st m m' _ c c' ((pb, A, tsz) :: LA') LBL errv).   (*                 , the try-first list in separate sentences *)
          all: try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LRF| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3].
          all: try first [exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact REL'| exact WF'| rewrite <- E1; exact PAY].
          all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| |]; cbn [disjoint_from]; unfold P_BAND_OFF, P_PRIME_OFF; repeat split; try exact I; first [clear - ALO SPLO FSZ SLR; lia| lia]).
        all: subst d' c'; vmcbn; dvcbn; try reflexivity; try assumption. }
      (* [comment removed for export] *)
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implM psegs ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})) ;;; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (Z.to_N slotZ)) dm) st
          (hputP_post F d m sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
          (MS (mkR y1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros dm Hdm. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind. apply implMD_ret. apply evt_done.
        unfold hputP_post.
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := zlength bs |}) = d').
        { subst d' enew. unfold hput_e. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|].
        split. { eapply (presP_arm F st ((pb, A, tsz) :: LA') LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_refl|].
        split; [apply dinv_clear_slot; exact DINV1|].
        split; [| exact DINV']. subst d' enew. unfold hclr, hput_e. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice. reflexivity. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMD_ret. apply evt_done. cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_fr_lib.implMD_modify_bind.
        assert (KRET : forall st0, (KILLD kd (h_p e0) (h_n e0) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit) (hclr (Z.to_N slotZ) d1) st0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) st0).
        { intros st0. unfold z_killD. destruct (h_p e0) as [[bs'|bs'|z ds|z st1]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
          - apply NK4. apply (proj2 KI). exists z, st1. reflexivity. }
        unfold hclr in KRET |- *.
        eapply (implMD_run _ (fun dd => (tt, dd))); [intros st0; apply KRET|]. apply evt_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    - (*                  helper split, not this helper's victim case *)
      intros EK; exfalso; apply KSEL; rewrite EK; cbn [In]; left; reflexivity.
    - (*                  helper split, not this helper's victim case *)
      intros EK; exfalso; apply KSEL; rewrite EK; cbn [In]; right; left; reflexivity.

  Qed.

  Lemma hput_siteP : forall F (d : DS) st m c (kind : Z) (o : DslZlib.zobj) (bs : list Z) (pb : bptr) (tsz : Z) (ar : list (bptr * Z))
      (LAg : list block) (m0 : mem) (d0 : DS) (ps0 : list Z) (LBL0 : list block)
      (sp : Z) (frame : list cell)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MINVC F d st m c -> dinv d ->
    rw_cells psegs m sp frame -> sp + Z.of_nat (cells_size frame) = ac_sp F -> sp mod 16 = 0 ->
    ac_sp F - ARM_STACK_P + KILL_STACK_P + 48 <= sp ->
    ((kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs ->
    d_arena d = (pb, tsz) :: ar -> 16 + zlength bs <= tsz ->
    bytes_at psegs m (mv_arena c + 16) (to_bytes bs) ->
    (forall (j : N) (ob : DslZlib.zobj), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some ob -> lib_payload (Some ob) = true ->
        ~ (mv_arena c <= nthN j (pws c) 0 < mv_arena c + tsz)) ->
    (* LibRepU revision             the head is not a scratch block, and no occupied slot holds its payload word
       (callers: grow_words_outside at the dsl_zalloc that granted the head) *)
    (4 <= length ar)%nat ->
    (forall (j : N), (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> mv_arena c + 16) ->
    (* route X on P (          , LUX_SLOT_TFP_P): the arena list by its chain, and the library before the head's grant
       (callers: their entry, before dsl_zalloc) at the same table *)
    arena_chain psegs m (mv_arena c) (d_arena d) LAg -> librep m0 d0 ps0 (tl LAg) LBL0 -> d_t d0 = d_t d ->
    bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_hput DslZlib.Lz KILLD kind (Some o) (zlength bs) d) st
      (hputP_post F d m sp frame kind o (zlength bs) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
      (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + 520)) (wz kind) (wz (mv_arena c + 16)) (wz (zlength bs)) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.   (*                  helper split, by the victim kind at the chosen slot *)
    intros until fc. intros AOK MI DINV FRM FSZ SP16 SPLO KO FB DAR TSZ PBS HV AR4 HW CHg LR0 ET0 RA2 FRM0.
    destruct (Z.eq_dec (hput_victim d) 3) as [S3|N3].
    { eapply hput_siteP_def; eassumption. }
    destruct (Z.eq_dec (hput_victim d) 4) as [S4|N4].
    { eapply hput_siteP_inf; eassumption. }
    eapply hput_siteP_nod; [eassumption ..|]. cbn [In]. intros [E|[E|[]]]; congruence.
  Qed.
End Sites.
