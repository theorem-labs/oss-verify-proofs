(*                      (                     ;              row 74): r2 EDITION r2-e1 of D17b/DUA/Tr2/Sp/A_copyTA.v,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_copyTA, from the 11-15         D17b/DUA/Sp/A_copyTA.v re-pointed to
   D17b/DUA/Tr2 (          's relabel / repath; ACI_BUFH bound (AddrA.d_stdin__buf + 0x20), ACI_RSEG bound
   (AddrA.seg1_lo + 0x1000), as          's A_pendGA / A_pendCloseA r1). STATEMENT CHANGES FOR r2 (the r2 register roles of
              's A_tr_closeA e2: at the clamp target_run+0x5660 s4 = the op index, s8 = the raw value, s6 = SHB,
   s7 = shadow_of (ac_fr F), s9 = V + 576, s10 = V, s11 = V + 192; arm_clampQA has parameters gp tp s0, no s10):
   (a) S3 / S4 / S5: V in s10 (11-15 s11); S4's rc <> 0 exit and S5 put the raw value 1 / 0 in s8 (11-15 s6). They are
       now word for word          's r2 icA_cpy / icA_noted / icA_put (D17b/DUA/Tr2/Pf/A_A23_head         ).
   (b) copy_tail_stmtA: binders (s0 x5 x6 x7 x12 x13 x14 x15 x16 x17 x21 x24 x28 x29 x30 x31) (11-15: s0 s10 .. x20 x22 ..);
       the call's register file s4 = opk, s5 = x21, s6 = SHB, s7 = shadow_of (ac_fr F), s8 = x24, s9 = V_A F + 576,
       s10 = V_A F, s11 = V_A F + 192 (11-15: s5 = opk, s7 = shadow, s8 = SHB, s9 = 1, s10 free, s11 = V); the post
       arm_clampQA .. (wz (ac_gp F)) (wz RATP_A) s0 (no s10). Every other premise is the 11-15 text's.
   (c) the proof: the same route; the CALL register list and the two arm_clampQ_introA calls follow (a)-(b).
   The 11-15 headers follow; where they name registers, (a)-(b) supersede them. *)
(*        (G2 piece 4; the     's        of                       this text is MINE). SPECULATIVE until           
   freezes the statement (copy_kA, the Section hypotheses, copy_tail_stmtA).
   EDITION pf-r3 = pf-r2          with NO LOCAL CLAMP INTRO (the board,                   (4)): the post is
         's [A_tr_closeA.arm_clampQA] (r2 6239a1de), entered by ITS [arm_clampQ_introA]; this text keeps only
   [endR_of_mfA]: the tail's own steps to       's [arm_endRA] from its own forms of the facts (fpA, the c-form
   invariant, the frame's cells, the mf-frame). [ASpKitS.afk_keepVA] (r1 9303dbfb) is cited. The statement
   copy_tail_stmtA is pf-r2's, word for word.

   Orig/DUA/Sp/A_copyTA: THE COPY TAIL OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run): arm 12 def_copy
   and arm 23 inf_copy from their library call on: deflateCopy / inflateCopy, the note, dsl_hput, the arm's end at
   the clamp entry target_run + 0x58e8. It restates the patched DUA/Sp/A_copyTA.copy_tail_stmtA (       ) for the
   inlined arm, with the same generic parameters, and ports its proof. WHAT DIFFERS FROM THE PATCHED STATEMENT:
   (1) NO dsl_step FRAME AND NO FAKE FRAME OF dsl_step: the sites' context is F itself (actx_okA F, with
       ac_sp F = ac_s1 F + A_TRF_SIZE), not push_fkA F (the class-3 frame F'); sp = s1 = ac_s1 F; the caller's frame
       is target_run's own, [aframeA F T X (wz hnv) sn stw h2 fsv] (the out slot holds hnv) with [afkA F] (the
       fake frame's locals in their between-arms state); the four premises on F' (its block, its header, its flag,
       its mapped shadow) are GONE.
   (2) THE END IS THE CLAMP ENTRY, NOT dsl_step's EXIT: the post is [A_tr_closeA.arm_clampQA .. F RNG0 opk d00 m00 T
       sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0 s10]: the machine at A_T_CLAMP with the contract's register file
       (arm_regsA: s5 = the op index, s6 = the arm's raw result) and [arm_endRA]. The accounting is NOT in this
       statement: an arm's top splits arm_actA with A_tr_closeA.implMDA_bindDA, gives its walk that post (this tail
       and the arm's own SKIP exits end in it), and closes with A_tr_closeA.arm_clampQ_closeA.
   (3) THE REGISTER FILE at the call is the original's: s2 = the source, s3 = the destination, s5 = the op index,
       s7 = the fake frame's shadow address, s8 = SHB, s9 = 1, s11 = V.
   (4) THE ARM's MACHINE PIECES ARE THREE HYPOTHESES (the patched text had two and walked dsl_hput's return itself):
       S3 (back from the copy -> dsl_note's entry), S4 (back from the note -> the clamp with s6 = 1 | dsl_hput's
       entry), S5 (back from dsl_hput -> the clamp with s6 = 0). In the original arms 12 and 23 SHARE the code of
       dsl_hput's call and return (target_run + 0x1974 .. + 0x1988): arm 12 jumps into arm 23's piece. Their built
       instances:       's A12_segA.dcA_cpy / dcA_noted / dcA_put,       's A23_segA.icA_cpy / icA_noted / icA_put.
   (5) NEW PARAMETERS: [opk] (the op index: 12 or 23) and [hb] (dsl_hput's return address).
   (6) THE THREE LAWS OF THE FAKE FRAME's RELEASE (FREL, RTMS, AFLAG) ARE GONE: no fake frame is released here.
   Everything else is the patched statement's, word for word, over the Orig twins of the sites' statements
   (A_copyCS.copy_call_stmtA, A_nsiteS.note_siteA_stmt, A_hputLS.hput_siteLA_stmt).
   THE PROOF is the patched proof (DUA/Sp/A_copyTA l.517-917) with F for F2, target_run's frame for dsl_step's and
   the clamp's post for the arm exit; the helper lemmas before it are the patched text's (l.63-140, l.170-310) with
   the Orig prefixes; NEW here: endR_of_mfA.
   The Orig twin of the footprint tactics (AFpkTacA: fpAk, fptr) is not Required here: the proof cites
   AFpZoneA.fpA_fpk and AFpZone.fpk_trans by name.
   No unfinished proof, no assumed constant. *)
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_hputLS A_pendGA A_pendCloseA A_copyCS A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ShadowKitA ASpPres AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA A_tr_closeA ASpKitS.   (*       's: the clamp entry, the walk's post predicates, afk_keepVA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.   (* r2 path:              's d1606ca7 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA Callee6a RtCellsA ImplAKit FrameOccA GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShzHeapA.   (* r2 path:          's 2d32162d *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* ===================================================================== *)
(** ** image-free facts: the copy line, lists, mapped bytes               *)
(* ===================================================================== *)
Lemma udigits_aux_lengthCT : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthCT : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthCT 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthCT : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthCT (- v)). pose proof (udecZ_lengthCT v). destruct (v <? 0); cbn [length]; lia. Qed.

(** U's A_copyT.copy_line_len / copy_line_bytes *)
Lemma copy_line_lenA : forall tag rc, zlength tag <= 200 -> 1 <= zlength (A_copyL.copy_line tag rc) <= 239.
Proof.
  intros tag rc LT. unfold A_copyL.copy_line, zlength, DslZlib.nl in *.
  pose proof (sdecZ_lengthCT rc) as L1. generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length]. lia.
Qed.
Lemma copy_line_bytesA : forall tag rc, Forall (fun ch => 0 <= ch < 256) tag ->
  Forall (fun ch => 0 <= ch < 256) (A_copyL.copy_line tag rc).
Proof.
  intros tag rc BT. unfold A_copyL.copy_line, DslZlib.nl.
  repeat first [exact BT| apply bytes_ok_sdecZ| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32CT : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. rewrite (Z.mod_eq x (2^64)) by lia.
  replace (x - 2^64 * (x / 2^64)) with (x + (- (x / 2^64) * 2^32) * 2^32) by lia. apply Z.mod_add. lia.
Qed.

Lemma nodup_app_apartCT : forall {T} (l1 l2 : list T) x y, List.NoDup (l1 ++ l2) -> In x l1 -> In y l2 -> x <> y.
Proof.
  intros T l1. induction l1 as [|h t IH]; intros l2 x y ND Hx Hy; [destruct Hx|].
  inversion ND as [|h' t' NI ND']; subst. destruct Hx as [<-|Hx].
  - intros <-. apply NI. apply in_or_app. right. exact Hy.
  - exact (IH l2 x y ND' Hx Hy).
Qed.

(** every slot of a ztinv state agrees with the table (LibRepU.ztinv_slot over the ASan D-state) *)
Lemma ztinv_slotA : forall (d : DS) i, ZtInvU.ztinv d -> (i < length (d_h d))%nat -> zt_slot_okA (d_t d) (nth i (d_h d) h_empty).
Proof.
  intros d i H Hi. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH).
  pose proof (nth_In (d_h d) h_empty Hi) as IN. unfold zt_slot_okA.
  destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|] eqn:E; try exact I.
  - split; [| exact (DH _ z ds IN E)].
    destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
    apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
    pose proof (LibRepAP.zi_head_posA _ HF 0 Gin). lia.
  - split; [| exact (IC _ z st IN E)].
    destruct (RI _ z st IN E) as [G0|Gv]; [left; exact G0| right]. split; [exact Gv|].
    apply (FT _ z st IN E). intros G0. rewrite G0 in Gv. pose proof H as ((HF & _) & IB & _).
    pose proof (LibRepAP.zi_head_posA _ HF 0 (LibRepAP.zi_view_headA _ IB 0 Gv)). lia.
Qed.

(** dsl_hput's D-state step, seen through mf (U's A_copyT.mf0_hput_shapeC over u8DA) *)
Lemma mf0_hput_shapeA : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (A_hsiteS.u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (prstep_mf _ _ (u8D_prstep dA) PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma mapped_keepCT : forall (m m' : word -> option byte) a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m a n ->
  (forall x, a <= x < a + n -> m' (Mem.wa x) = m (Mem.wa x)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m' a n.
Proof.
  intros m m' a n MP K x Hx. specialize (K (bv_unsigned x) Hx). unfold Mem.wa in K. rewrite Z_to_bv_bv_unsigned in K.
  rewrite K. apply MP. exact Hx.
Qed.

Section CopyTailA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  #[local] Abbreviation KILLDA := (@z_killD PStateA aptrA zkill_def zkill_inf).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

  (** a copy arm from its library call on (ZArmsGen.op_def_copy / op_inf_copy's tail, by conversion): the patched
      text's definition, word for word *)
  Definition copy_kA {S : Type} (cpy : zhooks zghost -> S -> ZIface.SM zghost (option S * Z)) (mk : zstrm -> S -> zobj)
      (kind : Z) (tag : list Z) (z : zstrm) (st : S) (hn : Z) : MD PStateA aptrA zt zobj Z :=
    r <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => cpy hk st) ;;
    let '(od, rcv) := r in
    znote psa_so set_so_psa (A_copyL.copy_line tag rcv) ;;;
    match od with
    | Some dd => if rcv =? Z_OK
                 then (_ <- DslPrimD.dsl_hput DslZlib.Lz KILLDA kind (Some (mk z dd)) hn ;; DslPrimD.ret DSL_OK)
                 else DslPrimD.ret DSL_LIBERR
    | None => DslPrimD.ret DSL_LIBERR
    end.

  #[local] Abbreviation AHEAPa0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).

  (** *** a call that keeps every client address outside X, X in the arena list's blocks or the hook's counters,
      keeps the arm-level preservation (A_sitesA.zkeep_minvA's presFA clause, with X for V's window) *)
  Lemma presF_callXA : forall F RNG RNG' s s' LA LBL NL sp m m' (X : Z -> Prop),
    actx_siteA F -> AHEAPa0 (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    AHEAPa0 (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI0 (LBa F LA LBL) sp a ->
       ~ X a -> m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG RNG' s s' LA LBL NL sp m m' X AOK HP HP' SPL SPS ZP XB a Ha HC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    (* where X lies: a block of LA (inside the heap's window, below ATOP), or the hook's counters (dsl.c's statics) *)
    assert (XH : forall x, X x ->
                 (exists b, In b LA /\ ab3_addr b <= x < ab3_addr b + ab3_size b
                            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b))
                 \/ (A_DSLC_LO <= x < A_DSLC_HI)).
    { intros x Xx. destruct (XB x Xx) as [(b & Hb & Hr)|Hh]; [left| right].
      - exists b. split; [exact Hb|]. split; [exact Hr|].
        exact (proj1 (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    assert (XLT : forall x, X x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= x < ATOP \/ x < AddrA.img_hi).
    { intros x Xx. destruct (XH x Xx) as [(b & _ & Hr & BK)|Hd]; [left| right].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK |- *. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. lia. }
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa.
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      destruct (XH _ Xa) as [(b & _ & Hr & BK)|Hd].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. unfold SHB in SR. lia. }
    (* a block of the caller's heap list or a callers' frame: apart from every block of LA *)
    assert (APX : forall b, In b (LBa F LA LBL) -> (forall b', In b' LA -> b <> to_ablock b') ->
                  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= x
                            < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b -> ~ X x).
    { intros b Hb NE x Hx Xx.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (B0 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      destruct (XH x Xx) as [(b' & Hb' & Hr' & _)|Hd]; [| unfold A_DSLC_LO, A_DSLC_HI in Hd; lia].
      assert (IN' : In (to_ablock b') (LBa F LA LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Hb IN'
                    (NE b' Hb')) as DJ.
      destruct b' as [[p' A'] k']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in DJ. lia. }
    unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|]. intros Xa. destruct (XLT a Xa); unfold ARM_STACK_A in *; lia.
    - assert (INq : In (to_ablock bq) (LBa F LA LBL)) by (apply In_LBa_l; apply in_or_app; left; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists (to_ablock bq); split; [exact INq|]|].
      + destruct bq as [[p A] k]. unfold ab3_addr, ab3_size in Hr. cbn in Hr |- *. lia.
      + apply (APX (to_ablock bq) INq); [| destruct bq as [[p A] k]; unfold ab3_addr, ab3_size in Hr; cbn in Hr |- *; lia].
        intros b' Hb' E. unfold LBa in ND. rewrite map_app in ND.
        apply (nodup_app_apartCT (map to_ablock (ac_lb F)) (map to_ablock (LA ++ LBL) ++ ac_fk F) (to_ablock bq) (to_ablock b'));
          [rewrite app_assoc; exact ND| apply in_map; exact Hb| apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb'| exact E].
    - assert (INq : In bq (LBa F LA LBL)) by (apply In_LBa_fk; exact Hb).
      apply ZP; [exact Ha| right; right; left; exists bq; split; [exact INq| exact Hr]|].
      apply (APX bq INq); [| exact Hr].
      intros b' Hb' E. unfold LBa in ND.
      apply (nodup_app_apartCT (map to_ablock (ac_lb F ++ LA ++ LBL)) (ac_fk F) (to_ablock b') bq);
        [exact ND| apply in_map; apply in_or_app; right; apply in_or_app; left; exact Hb'| exact Hb| symmetry; exact E].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
      apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]|].
      intros Xa. destruct (XH a Xa) as [(b' & _ & Hr' & BK)|Hd].
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK. lia.
      + apply NA. left. exact Hd.
    - assert (A47 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Y|(bq & Hb & Hr)]; [lia|].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                      (In_LBa_fk F LA LBL bq Hb)) as (HB0 & _ & HB).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. lia. }
      destruct Ha' as [Y|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
        split; [left; lia| symmetry; apply A_sitesA.shad_shadow_of].
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP (In_LBa_fk F LA LBL _ Hb) HP'
                      (In_LBa_fk F LA (NL ++ LBL) _ Hb) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * apply ZP; [exact Ha| | exact (XNS a' A47)]. right; right; right. exists a'.
          split; [right; right; exists cl, bA, bn; split; [apply In_LBa_fk; exact Hb| exact Hr]|].
          symmetry; apply A_sitesA.shad_shadow_of.
  Qed.

  (** *** a slice of a live heap block: in the footprint with its shadow, zero shadow over whole granules *)
  Lemma blk_sliceA : forall L RNG st LB m p A n P len,
    AHEAPa0 L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> (P - A) mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> P + len <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len))
    /\ shz0 psegs m P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + n) /\ A mod 16 = 0 /\ A + n <= ATOP.
  Proof.
    intros L RNG st LB m p A n P len HP IN H1 H2' H3 H4 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & RA & RS & ASH & _).
    assert (H2 : P mod 8 = 0) by (clear - H2' A16; Z.div_mod_to_equations; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
    cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
    pose proof (@ATOP_hi rc) as AH.
    assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
      by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RA| lia| lia]|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |].
      - rewrite <- A_sitesA.shad_shadow_of. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - rewrite NE, <- A_sitesA.shad_shadow_of.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    split.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.shz0_of_shz8A; [lia| exact H2| exact H3| exact H4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any; [exact ASH| lia| lia| | lia| lia| lia].
      clear - A16. Z.div_mod_to_equations. lia. }
    split; [exact ABK|]. split; [exact A16| exact ATP].
  Qed.

  (** MemInvAc at a fixed header map closes into librepA (LibRepAP.MemInvAc_closeA, for any hp) *)
  Lemma minvc_closeHA : forall HA F RNG d s m c,
    MemInvAc (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c ->
    MemInvAc (librepA srep_defA srep_infA trepA tfpA) hp AI glob_shzA F RNG d s m c.
  Proof.
    intros HA F RNG d s m c (LA & LBL & errv & H). exists LA, LBL, errv.
    repeat lazymatch type of H with _ /\ _ => let X := fresh "C" in destruct H as [X H] end.
    repeat (split; [first [assumption| exists HA; assumption]|]). assumption.
  Qed.
  (** THE WALK's POST AT THE CLAMP ENTRY (target_run + 0x58e8) is       's [A_tr_closeA.arm_clampQA] at
      gp := wz (ac_gp F), tp := wz RATP_A, entered by its [arm_clampQ_introA]. [endR_of_mfA]: this tail's own steps
      to the common part [arm_endRA] (the three ends of the tail use it): from the kept footprint, the invariant in
      its c-form, the frame's cells and the model's mf-frame. *)
  Lemma endR_of_mfA : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem)
      (ce : vmc) (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell) (n : Z) (fc : bv 32),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn stw h2 fsv) -> afkA F me ->
    presFA AI F (winArmA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fc.
  Proof.
    intros until fc. intros FPK FPe ESP AOK MC FRC AFK PR DI MF NB FC.
    pose proof FPe as (FSTK & _ & _ & _ & _ & FV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    apply (A_tr_closeA.arm_endR_introA LIB hp AI glob_shzA);
      [ exact FPK | exact FV
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
          [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia]
      | unfold MemInvA; exists ce; exact MC | exact FRC | exact AFK | exact PR | exact DI
      | exact (mf_arm_frame n _ _ MF NB) | exact FC ].
  Qed.

  (** *** the sites and laws the tail cites (the patched text's, at the Orig twins; ACI_SSP / ACI_BUFH at the
      original's addresses, as Orig/DUA/Sp/A_pendCloseA has them) *)
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA zkill_def zkill_inf.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o pv n nb) hp AI glob_shzA.
  Hypothesis NSITE_H : forall HA, A_nsiteS.note_siteA_stmt (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Hypothesis TFP : TREP_FP_A trepA tfpA.
  Hypothesis TAR : TREP_ARENA_A trepA tfpA.
  Hypothesis PI : A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis SDF : SREP_DEF_FRAME_A srep_defA.
  Hypothesis SIF : SREP_INF_FRAME_A srep_infA.
  Hypothesis TRF : TREP_FRAME_A trepA tfpA.
  Hypothesis LVM : forall HA m (d d' : DS) ps LA LBL, librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    librepAx srep_defA srep_infA trepA tfpA m d' ps LA LBL HA.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  (*                 ,            relabel e8 / e9 (           ): the 11-15 'buf+0x20' is stdin.c's buf + 0x20 (ACI_BUFH, was
     AddrA.d_stdout__buf + 0x20 by my older relabel); ACI_RSEG's end is AddrA.seg1_lo + 0x1000 (was a function-relative relabel
     that fell inside Allocator::ReInitialize) *)
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the copy call's hook (A_hookStmt) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the library representation's frame law (the close's LR_FRAME, at librepA) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.

  Section Gen.
    Context {S : Type}.
    Variable mk : zstrm -> S -> zobj.
    Variable kind : Z.
    Variable srepS : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> S -> Prop.
    Variable blksS : S -> list N.
    Variable keepS : S -> S -> Prop.
    Variable cpy : zhooks zghost -> S -> ZIface.SM zghost (option S * Z).
    (** tk: the call's ticks; ent: the library function's entry; STK: the call's stack; cb / nd / hb: the return
        addresses of the copy call, of the note and of dsl_hput; fmtA: the note's format; opk: the op index *)
    Variables (tk ent STK cb nd hb fmtA : Z) (opk : N) (TRS : list (list Z)) (tag fmt : list Z).
    (** the object: its representation is the slot's, a stream payload of the arm's kind *)
    Hypothesis MK_OF : forall m L HA pv z s, srepS m L HA pv z s -> A_hputLS.srep_ofA srep_defA srep_infA m L HA pv (mk z s).
    Hypothesis MK_BLKS : forall z s, obj_blksA (Some (mk z s)) = blksS s.
    Hypothesis MK_PAY : forall z s, lib_payload (Some (mk z s)) = true.
    Hypothesis MK_KIND : forall z s, (kind = K_DEF /\ exists z' ds, mk z s = ZO_def z' ds)
                                     \/ (kind = K_INF /\ exists z' st0, mk z s = ZO_inf z' st0).
    Hypothesis MK_ZT : forall t z s s' n, zt_slot_okA t (A_hsiteS.hput_eA kind (mk z s) n) -> keepS s s' ->
      zt_slot_okA t (A_hsiteS.hput_eA (kind_ofA (Some (mk z s'))) (mk z s') n).
    (** the call *)
    Hypothesis CALL : A_copyCS.copy_call_stmtA AI RESV srepS blksS keepS cpy tk ent STK TRS.
    Hypothesis STK_OK : 0 < STK /\ STK + A_TRF_SIZE <= ARM_STACK_A - 4096.
    Hypothesis CB2 : 0 <= cb < 2^64 /\ cb mod 2 = 0.
    Hypothesis HB2 : 0 <= hb < 2^64 /\ hb mod 2 = 0.
    (** the note's format and line (A_copyL's) *)
    Hypothesis FMTS : A_nsiteS.fmt_staticA fmtA fmt = true.
    Hypothesis REND : forall rcv, -2^31 <= rcv < 2^31 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders fmt
        [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv] (A_copyL.copy_line tag rcv).
    Hypothesis FPC : forall rcv,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.fp_calls (length fmt) fmt
        [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv] = [].
    Hypothesis TAGL : zlength tag <= 200.
    Hypothesis TAGB : Forall (fun ch => 0 <= ch < 256) tag.
    (** THE ARM's THREE MACHINE PIECES, in the r2 register file (sp = s1 = S1, s10 = V; r2-e1: 11-15 had V in s11).
        Their r2 instances:          's D17b/DUA/Tr2/Pf/A_A23_head icA_cpy / icA_noted / icA_put (arm 23; d11e0478),
        word for word with nd = A_IC23_RET_NOTE, fmtA = A_FMT_infcopy23A, cb = A_IC23_RET_CPY, hb = A_IC23_RET_HPUT,
        kind = 4; arm 12's (def_copy) shares the put piece target_run+0x4308 .. +0x431c.
        S3: back from the copy (a0 = rc) -> dsl_note(V, fmtA, rc), s2 = rc *)
    Hypothesis S3 : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rv : word)
        (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR (wz nd) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz fmtA) rv
                 x13 x14 x15 x16 x17 rv x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
            FR (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) rv x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
            FR (ret_pc (wz cb)) fc None m (seg_rom psegs)).
    (** S4: back from the note (s2 = rc, s3 = the destination): rc <> 0 -> s8 = 1, the clamp entry |
        rc = 0 -> dsl_hput(V, kind, the destination, hn), hn read from the frame's out slot S1 + 568
        (r2-e1: the raw value in s8, 11-15 s6) *)
    Hypothesis S4 : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (rcv : Z) (hv dv : word)
        (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      -2^31 <= rcv < 2^31 -> 0 <= S1 -> S1 + 704 <= 2^47 ->
      rw_cells psegs m (S1 + 568) [C8 hv] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (S1 + 568) 8 ->
      (rcv <> 0 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
           (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                    (wz rcv) dv x20 x21 x22 x23 (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
               FR (wz A_tr_tailA.A_T_CLAMP) fc None m (seg_rom psegs))) ->
      (rcv = 0 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
           (MS (mkR (wz hb) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz kind) dv hv x14 x15
                    x16 x17 (wz 0) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
               FR (wz AddrA.f_dsl_hput) fc None m (seg_rom psegs))) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz rcv) dv x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
            FR (ret_pc (wz nd)) fc None m (seg_rom psegs)).
    (** S5: back from dsl_hput -> s8 = 0, the clamp entry (r2-e1: s8, 11-15 s6) *)
    Hypothesis S5 : forall (FR : bvmap 5 word) (fc : bv 32) (S1 vA : Z)
        (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
        (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 (wz 0) x25 (wz vA) x27 x28 x29 x30 x31)
            FR (wz A_tr_tailA.A_T_CLAMP) fc None m (seg_rom psegs)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNG Q
        (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
            FR (ret_pc (wz hb)) fc None m (seg_rom psegs)).

    (** THE TAIL STATEMENT: at the copy call's entry in target_run's own frame (sp = s1 = ac_s1 F), after the want
        site and the inlined dsl_zalloc: the opened invariant at the grown arena list (at a fixed header map) and the
        representation before the grant; the source slot; the new block holding a fresh z_stream; target_run's frame
        with the out slot = hnv and the fake frame's locals; the arm-level preservation and the model frame so far
        -> the walk's post at the clamp entry *)
    Definition copy_tail_stmtA : Prop :=
      forall (F : actxA) (RNG0 RNG : footprint) (d00 d0 d : DS)
             (s : PStateA) (m00 m : mem) (c : vmc) (pb : aptrA) (Ab : Z) (LA0 LBL : list ablk3) (errv : word) (HA : Z -> option Z)
             (slot : N) (hnv pv : Z) (z : zstrm) (st : S) (k : Z) (pdj : list byte)
             (T : atrsA) (X : ascrA) (sn stw h2 : word) (fsv : list cell)
             (s0 x5 x6 x7 x12 x13 x14 x15 x16 x17 x21 x24 x28 x29 x30 x31 : word)
             (FR : bvmap 5 word) (fc : bv 32),
        actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG ->
        MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG d s m c
          ((pb, Ab, 128) :: LA0) LBL errv ->
        librepAx srep_defA srep_infA trepA tfpA m d0 (pws c) LA0 LBL HA ->
        d_t d0 = d_t d -> d_h d0 = d_h d -> d_blocks d0 = d_blocks d ->
        (* the arm's room at its entry, the ticks and lines so far (k), the call's ticks (tk) and the note's line *)
        dinv d -> 0 < zlength (d_prog d) -> mf k d00 d -> 0 <= k -> arm_room d00 -> 0 <= tk -> k + tk + 1 <= ARM_TICKS_MAX ->
        presFA AI F (winArmA F) m00 m ->
        (* the source slot *)
        (slot < 16)%N -> 0 <= hnv < 2^64 -> 0 < pv < 2^64 ->
        nthN slot (d_h d) h_empty = {| h_kind := kind; h_p := Some (mk z st); h_n := hnv |} -> nthN slot (pws c) 0 = pv ->
        srepS m (bmapA (d_blocks d) LBL) HA pv z st ->
        (* the inlined dsl_zalloc's block, at the arena's head: the copy's destination is its payload's first 112 bytes *)
        rw_cells psegs m (Ab + 16) [CB 112 pdj] ->
        (* target_run's frame (the out slot holds hnv) and the fake frame's locals *)
        cells_size fsv = 104%nat -> aframeA F T X (wz hnv) sn stw h2 fsv m -> afkA F m ->
        frm0 fc ->
        (* the allocator's reserve, the unwinder's traces *)
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
        In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)) ->
        Forall (fun t => In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))) TRS ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (copy_kA cpy mk kind tag z st hnv d) s
          (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 opk d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0)
          (MS (mkR (wz cb) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
                   (wz (Ab + 16)) (wz pv) x12 x13 x14 x15 x16 x17 (wz pv) (wz (Ab + 16)) (wz (Z.of_N opk)) x21 (wz SHB)
                   (wz (shadow_of (ac_fr F))) x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
              FR (wz ent) fc None m (seg_rom psegs)).

    Theorem copy_tail_genA : copy_tail_stmtA.
    Proof.
      unfold copy_tail_stmtA.
      intros F RNG0 RNG d00 d0 d s m00 m c pb Ab LA0 LBL errv HA slot hnv pv z st k pdj T X sn stw h2 fsv
             s0 x5 x6 x7 x12 x13 x14 x15 x16 x17 x21 x24 x28 x29 x30 x31 FR fc
             AOK ESP FP0 FPLE0 MO LX0 ET0 EH0 EB0 DI PRG MF0 K0 ROOM TK0 TKB PR0 SLT HNR PVR NTH PWS SRC FRESH FSV AFR AFK
             FRM0 ARS HKT TRSU.
      pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
      pose proof (actx_okA_site F AOK) as AOKs.
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                         & SMF0 & SMF32 & ATR).
      pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      pose proof ROOM as (RM1 & RM2 & RM3).
      pose proof CB2 as (CB0 & CBe). pose proof HB2 as (HB0 & HBe). pose proof STK_OK as (STK0 & STK1).
      unfold A_TRF_SIZE in STK1.
      pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STKm
                        & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
      assert (FP : fpA F RNG)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG0 RNG RNG _ _ m AOKs HP FPLE0 FP0).
      pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
      assert (WVA : forall a, winVA F a -> winArmA F a)
        by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
      pose proof LR as (_ & _ & LRL & _).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      (* ---- the new block (the arena's head) and the source's block (an old payload arena block) ---- *)
      assert (INQ : In (to_ablock (pb, Ab, 128)) (LBa F ((pb, Ab, 128) :: LA0) LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
      destruct (blk_sliceA _ _ _ _ _ pb Ab 128 (Ab + 16) 112 HP INQ ltac:(lia)
                  ltac:(replace (Ab + 16 - Ab) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
        as (RQ & RQS & ZQ & BKQ & A16 & ATQ).
      assert (BKQ' := BKQ). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKQ'.
      pose proof LX0 as (_ & (_ & SLR0) & _).
      pose proof (SLR0 (N.to_nat slot) ltac:(lia)) as SL.
      rewrite <- !nthN_nth, PWS, EH0, NTH in SL.
      assert (ILA : in_lib_arenaA LA0 pv 112).
      { unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & SL).
        destruct (MK_KIND z st) as [(_ & z' & ds & E)|(_ & z' & st0 & E)]; rewrite E in SL; exact (proj1 SL). }
      destruct ILA as (sb & SBin & SBE & SBS).
      pose proof (A_pendCloseA.pay_arena_In _ _ SBin) as SBL.
      destruct sb as [[psb Asb] nsb]. unfold ab3_addr, ab3_size in SBE, SBS. cbn [fst snd] in SBE, SBS.
      assert (INS : In (to_ablock (psb, Asb, nsb)) (LBa F ((pb, Ab, 128) :: LA0) LBL))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; right; exact SBL).
      destruct (blk_sliceA _ _ _ _ _ psb Asb nsb pv 112 HP INS ltac:(lia)
                  ltac:(rewrite SBE; replace (Asb + 16 - Asb) with 16 by lia; reflexivity) ltac:(reflexivity) ltac:(lia) ltac:(lia))
        as (RS & RSS & _ & BKS & _ & _).
      (* the destination is apart from the source stream and from the source's blocks *)
      assert (APART : forall a, Ab + 16 <= a < Ab + 16 + 112 ->
                ~ fp_strmA pv a /\ ~ fp_blksA (bmapA (d_blocks d) LBL) (blksS st) a).
      { intros a Ha. split.
        - intros FS. unfold fp_strmA in FS.
          pose proof (A_pendCloseA.head_apartA F (pb, Ab, 128) LA0 LBL (psb, Asb, nsb) ND
                        ltac:(apply in_or_app; left; exact SBL)) as NE.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INQ INS NE)
            as DJ.
          cbn in DJ. lia.
        - intros (b & blk & Hb & Lb & Rb). pose proof (A_pendCloseA.bmapA_In _ _ _ _ Lb) as INB'.
          pose proof (A_pendCloseA.head_apartA F (pb, Ab, 128) LA0 LBL blk ND ltac:(apply in_or_app; right; exact INB'))
            as NE.
          assert (INB2 : In (to_ablock blk) (LBa F ((pb, Ab, 128) :: LA0) LBL))
            by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact INB').
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INQ INB2 NE)
            as DJ.
          destruct blk as [[pk Ak] nk]. unfold ab3_addr, ab3_size in Rb. cbn in DJ, Rb. lia. }
      destruct (stk_split psegs _ _ (ac_s1 F) _ STKm ltac:(unfold ARM_STACK_A in *; lia)) as [STlo SThi].
      (* ==== the copy call (CALL, form (i)) ==== *)
      unfold copy_kA.
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (CALL (ac_L F) RNG d s (ac_lb F ++ (pb, Ab, 128) :: LA0) LBL (ac_fk F) HA m
                  (wz cb) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
                  x12 x13 x14 x15 x16 x17 (wz pv) (wz (Ab + 16)) (wz (Z.of_N opk)) x21 (wz SHB)
                  (wz (shadow_of (ac_fr F))) x24 (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
                  x28 x29 x30 x31 FR fc (ac_lo F) pv (Ab + 16) z st pdj);
          [ rewrite <- app_assoc; exact HP | exact ARS | exact HCI | exact LRL | exact AEF
          | exact (vw_sched32 _ WF) | pose proof (vw_alloc_n _ WF); lia
          | pose proof (mf_alloc_n _ _ _ MF0); unfold ARM_TICKS_MAX in *; lia
          | exact (vw_cfg _ WF) | exact (di_ids _ DI) | exact MI | exact RTC
          | rewrite unsigned_lit by lia; exact STlo | exact ALO | unfold HIGHMEM_LO; lia
          | rewrite unsigned_lit by lia; unfold ARM_STACK_A in *; lia
          | rewrite unsigned_lit by lia; lia
          | rewrite unsigned_lit by lia; clear - A32 ESPn; Z.div_mod_to_equations; lia
          | rewrite unsigned_lit by lia; unfold stk_shz0 in *;
            eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0]; unfold ARM_STACK_A in *; lia
          | reflexivity | rewrite unsigned_lit by lia; exact CBe | exact FRM0 | exact HKT | exact UZ1 | exact TRSU
          | exact SRC | lia
          | exists (psb, Asb, nsb); split; [apply in_or_app; right; right; exact SBL|];
            unfold ab3_addr, ab3_size; cbn [fst snd]; lia
          | exact FRESH | clear - A16; Z.div_mod_to_equations; lia | lia | exact ZQ
          | unfold amem_rng, SHB, HIGHMEM_LO; lia | lia
          | left; lia
          | exists (pb, Ab, 128); split; [apply in_or_app; right; left; reflexivity|];
            unfold ab3_addr, ab3_size; cbn [fst snd]; lia
          | exact APART | exact FSTK | exact FSTKS | exact FIMG | exact FIMGS | exact RQ | exact RQS | exact RS | exact RSS ]. }
      cbv beta. intros [[od rcv] d1] s1' RNG1 ms1 PO.
      cbv beta iota delta [A_copyCS.copy_postA] in PO.
      destruct PO as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1
                      & m1 & nb & NL & -> & FRM01 & ED1 & AN1 & IDS1 & NDnb & LRn & HP1 & SO1 & AEF1 & MI1 & RT1 & ST1 & SZ1
                      & ZP1 & RCR & OS).
      cbn [fst snd]. cbv beta iota.
      rewrite unsigned_lit in ST1, SZ1, ZP1 by lia.
      rewrite <- app_assoc in HP1, ZP1.
      (* ---- what every path keeps: target_run's frame (the call keeps the stack at/above its sp), the fake frame's
         locals and their shadow (every presFA at F) ---- *)
      unfold aframeA in AFR.
      set (frame := aframe_cells (ac_fr F) T X (wz hnv) sn stw h2 fsv) in *.
      assert (FSZ : Z.of_nat (cells_size frame) = 704)
        by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
      assert (XB : forall a, A_copyCS.copyX (Ab + 16) a ->
                   (exists b, In b ((pb, Ab, 128) :: LA0) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a).
      { intros a [Hs|Hh]; [left| right; exact Hh]. exists (pb, Ab, 128). split; [left; reflexivity|].
        unfold fp_strmA in Hs. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
      assert (XNA : forall a, ac_s1 F <= a < 2^47 -> ~ A_copyCS.copyX (Ab + 16) a).
      { intros a Ha [Hs|Hh]; [unfold fp_strmA in Hs; unfold ARM_STACK_A in *; lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold ARM_STACK_A in *. lia. }
      assert (FRC1 : rw_cells psegs m1 (ac_s1 F) frame).
      { eapply A_hsiteA.rw_cells_agreeA; [exact AFR|]. rewrite FSZ. intros a Ha.
        refine (proj1 (ZP1 a _ _ (XNA a _))); [unfold ARM_STACK_A in *; lia| left; unfold ARM_STACK_A in *; lia| lia]. }
      assert (PR1 : presFA AI F (winVA F) m m1).
      { eapply (presF_callXA F RNG RNG1 s s1' ((pb, Ab, 128) :: LA0) LBL NL (ac_s1 F) m m1 (A_copyCS.copyX (Ab + 16)));
          [ exact AOKs | exact HP | exact HP1 | unfold ARM_STACK_A in *; lia | lia | exact ZP1 | exact XB ]. }
      assert (AFK1 : afkA F m1) by exact (ASpKitS.afk_keepVA AI F m m1 AOK PR1 AFK).
      (* ---- the D-state after the call ---- *)
      pose proof (mf_alloc_n _ _ _ MF0) as MFan. pose proof (mf_pc _ _ _ MF0) as MFpc. pose proof (mf_fe _ _ _ MF0) as MFfe.
      pose proof (mf_out_bytes _ _ _ MF0) as MFob. pose proof (mf_prog _ _ _ MF0) as MFpg.
      assert (E1 : d_h d1 = d_h d /\ d_t d1 = d_t d /\ d_blocks d1 = nb ++ d_blocks d /\ d_arena d1 = d_arena d
                   /\ d_prog d1 = d_prog d /\ d_cfg d1 = d_cfg d /\ d_pc d1 = d_pc d /\ d_fe d1 = d_fe d
                   /\ d_out_bytes d1 = d_out_bytes d) by (rewrite ED1; repeat split; reflexivity).
      destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c) by (rewrite ED1; exact REL).
      assert (WF1 : vm_wf d1).
      { rewrite ED1. destruct WF; constructor; cbn; try assumption. unfold ARM_TICKS_MAX in *. lia. }
      assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b).
      { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI) as [FI _].
        pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
      assert (DI1 : dinv d1).
      { rewrite ED1. destruct DI as [W L Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
        - destruct W; constructor; cbn; try assumption. unfold ARM_TICKS_MAX in *. lia.
        - split.
          + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
            eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
          + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
            intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
      assert (MF1 : mf tk d d1) by (rewrite ED1; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
      assert (FP1 : fpA F RNG1)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
      assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia).
      pose proof (copy_line_lenA tag rcv TAGL) as LL1. pose proof (copy_line_bytesA tag rcv TAGB) as LB1.
      destruct od as [dd|].
      + (* ======== Z_OK: the copy is pending; the note; filed by dsl_hput ======== *)
        destruct OS as (RC0 & PMd & SRd & GZd). subst rcv.
        assert (ZOKd : zt_slot_okA (d_t d) (A_hsiteS.hput_eA (kind_ofA (Some (mk z dd))) (mk z dd) hnv)).
        { apply (MK_ZT (d_t d) z st dd hnv); [| exact GZd].
          pose proof LX0 as (_ & _ & _ & _ & _ & _ & LH16 & _ & _ & ZTI & _).
          pose proof (ztinv_slotA d0 (N.to_nat slot) ZTI ltac:(rewrite LH16; lia)) as OK0.
          rewrite <- nthN_nth, EH0, NTH, ET0 in OK0. exact OK0. }
        assert (MP1 : MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (mk z dd) (Ab + 16) hnv nb) hp AI glob_shzA
                        F RNG1 d1 s1' m1 c ((pb, Ab, 128) :: LA0) (NL ++ LBL) errv).
        { eapply (A_pendCloseA.pend_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TAR PI hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                    ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG F RNG RNG1 d0 d d1 s s1' m m1 c
                    (pb, Ab, 128) LA0 LBL NL errv (ac_s1 F) (mk z dd) hnv nb HA).
          all: first [ exact AOKs | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                     | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1
                     | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1 | exact Ec1 | exact Eh1 | exact Eb1
                     | exact LRn | exact FRS | apply MK_PAY | rewrite MK_BLKS; exact PMd | apply MK_OF; exact SRd | exact ZOKd
                     | (cbn; lia) | (unfold ARM_STACK_A in *; lia) ]. }
        assert (MC1 : MemInvAc (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (mk z dd) (Ab + 16) hnv nb) hp AI glob_shzA
                        F RNG1 d1 s1' m1 c)
          by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 c));
              exists ((pb, Ab, 128) :: LA0), (NL ++ LBL), errv; exact MP1).
        (* ==== the note ==== *)
        apply A_zallocA.implMDA_prefix.
        eapply (S3 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m1 (wz Z_OK)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NSITE_P (mk z dd) (Ab + 16) hnv nb F RNG1 d1 s1' m1 c fmt (A_copyL.copy_line tag Z_OK)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i Z_OK] fmtA (ac_s1 F) []);
            [ exact AOKs | exact FP1 | exact MC1 | exact SMF0 | exact SMF3
            | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
            | clear - A32 ESPn; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
            | exact FMTS
            | cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA];
              split; [split; [unfold Z_OK; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32CT]| exact I]
            | apply REND; unfold Z_OK; lia
            | apply FPC
            | exact LL1 | exact LB1 | exact OB1 | exact FRM01 ]. }
        cbv beta. intros [[] d2] s2' RNG2 ms2 (FPLE2 & PO2).
        destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02
                         & Ed2 & MC2 & PR12 & MU2 & WM2 & KP2).
        cbn [snd] in Ed2. subst d2. cbn [fst snd]. cbv beta iota. rewrite Z.eqb_refl.
        set (l1 := A_copyL.copy_line tag Z_OK) in *.
        change (A_nsiteS.vnote_dA true l1 d1) with (vnote_d true l1 d1) in *.
        pose proof (ArmKitM1A.vnote_d_pcfe true l1 d1) as (P2 & F2e & O2).
        assert (DI2 : dinv (vnote_d true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
        assert (MFn : mf 1 d1 (vnote_d true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; lia]).
        assert (MF2 : mf (k + tk + 1) d00 (vnote_d true l1 d1)).
        { eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF1| lia| lia]| exact MFn| lia| lia]. }
        assert (FP2 : fpA F RNG2)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPLE2 FP1).
        assert (FRC2 : rw_cells psegs m2 (ac_s1 F) frame).
        { eapply A_hsiteA.rw_cells_agreeA; [exact FRC1|]. rewrite FSZ. intros a Ha. apply KP2. lia. }
        assert (AFK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m1 m2 AOK PR12 AFK1).
        destruct (proj1 (MemInvAc_iff _ hp AI glob_shzA F RNG2 _ s2' m2 _) MC2) as (LA2 & LBL2 & errv2 & MO2).
        pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F)
                     (aflo_cells (ac_fr F) T X) _) FRC2) as [_ F8x].
        rewrite aflo_cells_size in F8x. change (Z.of_nat 568) with 568 in F8x.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F + 568)
                     [C8 (wz hnv)] _) F8x) as [F8 _].
        pose proof FP2 as (FSTK2 & _).
        (* ==== rc = 0: dsl_hput(V, kind, d, n) ==== *)
        apply A_zallocA.implMDA_prefix.
        eapply (S4 FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m2 Z_OK (wz hnv) (wz (Ab + 16)));
          [ unfold Z_OK; lia | lia | lia | exact F8
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
              [exact FSTK2| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia]
          | intros X0; exfalso; apply X0; reflexivity | intros _ ].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (HPUT F RNG2 (vnote_d true l1 d1) s2' m2 _ LA2 LBL2 errv2 kind (mk z dd) (Ab + 16) hnv nb (ac_s1 F) frame);
            [ exact AOKs | exact FP2 | exact MO2 | exact DI2
            | rewrite (mf_prog _ _ _ MFn), Ep1; exact PRG
            | exact FRC2 | rewrite FSZ; lia
            | clear - ESPn; lia   (* r4: the contract set r4 (board                  ): sp <= ac_sp F - 32 *)
            | clear - A32 ESPn; Z.div_mod_to_equations; lia
            | unfold ARM_STACK_A, KILL_STACK_A; lia
            | apply MK_KIND | exact HNR
            | rewrite unsigned_lit by lia; exact HBe
            | exact FRM02 ]. }
        cbv beta. intros [slot3 d3] s3' RNG3 ms3 (FPLE3 & PO3).
        cbv beta iota delta [A_hputLS.hputLA_postA] in PO3.
        destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & m3 & dk
                         & c3 & -> & FRM03 & MC3 & FRc3 & PR23 & Eslot & KF3 & DK3 & Ed3 & DI3 & SL16 & PW3 & WV3).
        cbn [fst snd]. cbv beta.
        apply A_hsiteA.implMDA_retD'.
        eapply (S5 FR3 fc3 (ac_s1 F) (V_A F) _ RNG3 m3).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        assert (MF3 : mf (k + tk + 1) d00 d3).
        { rewrite Ed3. replace (k + tk + 1) with (k + tk + 1 + 0) by lia.
          eapply mf_trans; [exact MF2| eapply mf0_hput_shapeA; [exact KF3| rewrite P2, F2e, Epc1, Efe1; lia]| lia| lia]. }
        assert (FPLE03 : fpk (ac_L F) RNG0 RNG3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE0|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE2| exact FPLE3]. }
        assert (FP3 : fpA F RNG3)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG2 RNG3 RNG _ _ m AOKs HP FPLE3 FP2).
        refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNG3 opk DSL_OK d00 d3 s3' T X (wz hnv) sn stw h2
                  fsv m00 m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold DSL_OK; lia) _).
        eapply (endR_of_mfA F RNG0 RNG3 d00 d3 s3' m00 m3 c3 T X (wz hnv) sn stw h2 fsv (k + tk + 1));
          [ exact FPLE03 | exact FP3 | exact ESP | exact AOK | exact MC3 | exact FRc3
          | exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AFK2)
          | eapply (ASpPres.presFA_trans AI F); [exact PR0|];
            eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA];
            eapply (ASpPres.presFA_trans AI F); [exact PR1|];
            eapply (ASpPres.presFA_trans AI F); [exact PR12| exact PR23]
          | exact DI3 | exact MF3 | unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia
          | exact FRM03 ].
      + (* ======== the copy failed: no grant; the note; DSL_LIBERR ======== *)
        destruct OS as (RCN & -> & ->).
        assert (MP1 : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG1 d1 s1' m1 c
                        ((pb, Ab, 128) :: LA0) ([] ++ LBL) errv).
        { eapply (A_pendCloseA.plain_closeA_fpk srep_defA srep_infA trepA tfpA AI TFP TAR hp glob_shzA GS_ACI ACI_DSLC ACI_ERRNO
                    ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG SDF SIF TRF LVM F RNG RNG1 d0 d d1 s s1'
                    m m1 c (pb, Ab, 128) LA0 LBL errv (ac_s1 F) HA).
          all: first [ exact AOKs | exact MO | exact LX0 | exact ET0 | exact EH0 | exact EB0
                     | exact FPLE1 | exact ZP1 | exact HP1 | exact SO1 | exact AEF1 | exact MI1 | exact RT1 | exact ST1
                     | exact REL1 | exact WF1 | exact Ea1 | exact Et1 | exact Ep1 | exact Ec1 | exact Eh1
                     | (rewrite Eb1; reflexivity)
                     | (cbn; lia) | (unfold ARM_STACK_A in *; lia) ]. }
        assert (MC1 : MemInvAc (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG1 d1 s1' m1 c)
          by (apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG1 d1 s1' m1 c));
              exists ((pb, Ab, 128) :: LA0), ([] ++ LBL), errv; exact MP1).
        (* ==== the note ==== *)
        apply A_zallocA.implMDA_prefix.
        eapply (S3 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m1 (wz rcv)). apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NSITE_H HA F RNG1 d1 s1' m1 c fmt (A_copyL.copy_line tag rcv)
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv] fmtA (ac_s1 F) []);
            [ exact AOKs | exact FP1 | exact MC1 | exact SMF0 | exact SMF3
            | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
            | clear - A32 ESPn; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
            | exact FMTS
            | cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA];
              split; [split; [exact RCR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32CT]| exact I]
            | apply REND; exact RCR
            | apply FPC
            | exact LL1 | exact LB1 | exact OB1 | exact FRM01 ]. }
        cbv beta. intros [[] d2] s2' RNG2 ms2 (FPLE2 & PO2).
        destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FRM02
                         & Ed2 & MC2 & PR12 & MU2 & WM2 & KP2).
        cbn [snd] in Ed2. subst d2. cbn [fst snd]. cbv beta.
        set (l1 := A_copyL.copy_line tag rcv) in *.
        change (A_nsiteS.vnote_dA true l1 d1) with (vnote_d true l1 d1) in *.
        assert (DI2 : dinv (vnote_d true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
        assert (MFn : mf 1 d1 (vnote_d true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; lia]).
        assert (MF2 : mf (k + tk + 1) d00 (vnote_d true l1 d1)).
        { eapply mf_trans; [eapply mf_trans; [exact MF0| exact MF1| lia| lia]| exact MFn| lia| lia]. }
        assert (FP2 : fpA F RNG2)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPLE2 FP1).
        assert (FRC2 : rw_cells psegs m2 (ac_s1 F) frame).
        { eapply A_hsiteA.rw_cells_agreeA; [exact FRC1|]. rewrite FSZ. intros a Ha. apply KP2. lia. }
        assert (AFK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m1 m2 AOK PR12 AFK1).
        pose proof (minvc_closeHA HA F RNG2 _ s2' m2 _ MC2) as MC2L.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F)
                     (aflo_cells (ac_fr F) T X) _) FRC2) as [_ F8x].
        rewrite aflo_cells_size in F8x. change (Z.of_nat 568) with 568 in F8x.
        pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F + 568)
                     [C8 (wz hnv)] _) F8x) as [F8 _].
        pose proof FP2 as (FSTK2 & _).
        (* ==== rc <> 0: ret DSL_LIBERR, s6 := 1, the clamp entry ==== *)
        apply A_hsiteA.implMDA_retD'.
        eapply (S4 FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m2 rcv (wz hnv) (wz (Ab + 16)));
          [ exact RCR | lia | lia | exact F8
          | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
              [exact FSTK2| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia]
          | intros _ | intros X0; exfalso; apply RCN; rewrite X0; reflexivity ].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        assert (FPLE02 : fpk (ac_L F) RNG0 RNG2).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE0|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE2]. }
        refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNG2 opk DSL_LIBERR d00 (vnote_d true l1 d1) s2' T X
                  (wz hnv) sn stw h2 fsv m00 m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  ltac:(unfold DSL_LIBERR; lia) _).
        eapply (endR_of_mfA F RNG0 RNG2 d00 (vnote_d true l1 d1) s2' m00 m2 _ T X (wz hnv) sn stw h2 fsv (k + tk + 1));
          [ exact FPLE02 | exact FP2 | exact ESP | exact AOK | exact MC2L | exact FRC2 | exact AFK2
          | eapply (ASpPres.presFA_trans AI F); [exact PR0|];
            eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA];
            eapply (ASpPres.presFA_trans AI F); [exact PR1| exact PR12]
          | exact DI2 | exact MF2 | unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *; lia
          | exact FRM02 ].
    Qed.
  End Gen.
End CopyTailA.
