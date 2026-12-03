(*                          for        (                      ;            ,    ,    ): D17b/DU/Tr2/Sp/P_fr_mut2.v = the UBSan
   twin of       's                            (md5                                 ), by                        the imports only
   (D17b/DU/Tr2/{PSpFrame, PSpInv, ArmStmtP}, D17b/DU/Sp/USpPres, the DU Tr2/Sp twins,       's DU Tr2/Sp/P_fr_lib for the DP
   Tr2/Pf/P_fr_lib, the UBSan image modules AddrU / DUImg / D17b.DU RMalloc*, StdioFiles, RDriver_iface). No statement changed;
   same names, same proofs. One comment changed: the two 11-15 raw addresses of the DP twin's PH2b comment are blanked (     ).
        two names have an 11-15 UBSan original with the same statement: fill_byte_range (D17b/DU/Sp/H_fill.v l.96) and
   arena_chain_keep (D17b/DU/Sp/A_sites.v l.98). Both originals import the 11-15 UBSan frame (D17b/DU/Sp/USpVm) and are not
   built on r2 (                built no), so they cannot be exported here; they are restated as in the DP twin. *)
(*                   (api r2         , lps         ): D17b/DP/Tr2/Sp/P_fr_mut2.v = the GENERIC part of the 11-15
   D17b/DP/Sp/P_fr_mut2.v (md5                                 ) over the r2 vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv}.
   Kept verbatim (11-15 lines 49-118 and 459-471): hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux,
   bytes_ok_hexw, fill_byte_range, fill_bytes_ok, wgrowP (+ _outside, _disjoint), arena_chain_keep, arena_chain_sizes,
   mf_note (over Tr2/Sp/PA_model's vnote_d / vnote_d_same,    ). NOT here: AINV, AINV_minvc, AINV_minv, minvc_AINV (in
   Tr2/Sp/P_fr_core); GOPEN, fresh_disjoint, ainv_close_grow, mut_line (arm 27:          ); ainv_reframe_note and
   anote_sitePx (note sites:        /          ); scr3_recast (the 11-15 96-byte scratch band, not on r2). The Section
   FrMut2 over AMP (ArmLawsP) is dropped: mf_note uses no law. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_vop_lib P_mut_lib P_tr_M P_mut_model PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** pure helpers: the line's pieces *)
(* ====================================================================== *)
Lemma hexdigits_aux_length : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc -> Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux. constructor.
Qed.

Lemma fill_byte_range : forall x, 0 <= fill_byte x < 256.
Proof. intros x. rewrite fill_byte_spec. apply Z.mod_pos_bound. lia. Qed.
Lemma fill_bytes_ok : forall k x, Forall (fun b => 0 <= b < 256) (fst (fill_bytes k x [])).
Proof.
  induction k as [|k IH]; intros x; [constructor|].
  rewrite (proj1 (fill_bytes_cons k x)). constructor; [apply fill_byte_range| apply IH].
Qed.

(** the footprint of an arm-internal edit: the stack below SPF, V, the fresh block's payload *)
Definition wgrowP (W : list (Z * Z)) (lo sp vA A n : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= sp) \/ (vA <= fst iv /\ snd iv <= vA + VSIZE) \/ (A + 16 <= fst iv /\ snd iv <= A + n + 16)) W.
Lemma wgrowP_outside : forall W lo sp vA A n x,
  wgrowP W lo sp vA A n -> (x < lo \/ sp <= x) -> ~ (vA <= x < vA + VSIZE) -> ~ (A + 16 <= x < A + n + 16) -> outside W x.
Proof.
  intros W lo sp vA A n x WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.
Lemma wgrowP_disjoint : forall W lo sp vA A n B k,
  wgrowP W lo sp vA A n -> (B + k <= lo \/ sp <= B) -> (B + k <= vA \/ vA + VSIZE <= B) -> (B + k <= A + 16 \/ A + n + 16 <= B) -> disjoint_from W B k.
Proof.
  intros W lo sp vA A n B k WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

(** the arena chain rides through anything that keeps the header cells of the blocks of [LA] (su A_sites.arena_chain_keep) *)
Lemma arena_chain_keep : forall m m' head ar LA,
  (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
  arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
Qed.

(** every block of an arena chain is at most a header plus DSL_BUF_MAX bytes *)
Lemma arena_chain_sizes : forall m head ar LA b, arena_chain psegs m head ar LA -> In b LA -> 16 <= blk_size b <= 16 + 65536.
Proof.
  intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A] sz] LA] b CH Hb; cbn in CH, Hb |- *; try contradiction.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). destruct Hb as [<-|Hb]; [cbn; lia|]. eapply IH; [exact CH'| exact Hb].
Qed.


Section P_fr_mut2T.
  Context {rc : runConstT}.
  Lemma mf_note : forall k (d d1 : DS) (fold : bool) l,
    mf k d d1 -> 0 <= k -> 0 <= zlength l <= 239 -> mf (k + 1) d (vnote_d fold l d1).
  Proof.
    intros k d d1 fold l MF K0 LL.
    pose proof (vnote_d_same fold l d1) as (EA & EH & ET & EB & EP & EC & ES & EN & EPC & EFE & EL).
    destruct MF as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 [nw Q24] [na Q25] Q26].
    unfold vnote_d in *. destruct (d_terse d1) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d1 + zlength l))];
      constructor; dvcbn; rewrite ?TE; try assumption; try lia.
    all: first [ (exists na; exact Q25) | (exists nw; exact Q24) | (exists (l :: nw); rewrite Q24; reflexivity) ].
  Qed.

  (* ==================================================================== *)
  (** ** PH2b: at the dsl_note shim with the "mutate ..." line's arguments (two 11-15 addresses, blanked): note, report, PH3 *)

End P_fr_mut2T.
