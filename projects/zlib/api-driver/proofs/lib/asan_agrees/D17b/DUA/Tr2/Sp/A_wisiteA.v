(*           r2 port, claim                 (          ):         D17b/DUA/Sp/A_wisiteA.v (md5
   a13894d1b3d8aa35748d844646933451, replay 0) retargeted by           's relabel_a1 / repath_a1 / strmap_a1
   (                ) and the two hand rows (                   the Section's ACI_BUFH / ACI_RSEG ends are
   (AddrA.d_stdin__buf + 0x20) / (AddrA.seg1_lo + 0x1000), as the placed law AsanLawsA_r2 states them); the statement
   (A_wisiteS.want_inf_siteA_stmt) and the names kept. By hand: the uncited import ArmFrameA dropped; ACI_BUFH_SO gives
   the placed pend kits' spelling of ACI_BUFH (stdout's buf + 0x428, equal on r2); `cells_size_CB1W`.      speed: the
   granted path split off as two Section lemmas, want_inf_tail_choiceW (from the inlined choices) calling
   want_inf_tail_noteW (from the note) (each generated from a Show dump by             's                  , then
                       +                   ; dump decimals refolded to their AddrA names); `clear -` lia sets, bounds asserted
   once (QPOS / QAL8 / QBAND0, H64 / HAT / HSP), exact choices before lia ones, five closed side goals `abstract`ed.
   Kept, not addresses: the layout constants 0x7fff7f800000 (ATOP_MIN), 0x7fff7000 / 0x10007fff8000 (the ASan shadow
   gap's ends, wi_hooksA's band) (            rows). *)
(* s5 (      ,                 ),             Orig/ EDITION r0 over the mover's twin                                  (kept beside as .source), IN THE
   CONTRACT ROUND (ArmStmtA r4: the conjunct is `ac_sp F - 32 <= al_top (ac_L F)`;             's rulings on the site
   texts): the proof over A_wisiteS's new premise (one name more in the intros). A caller closes the premise by `lia` from where its sp stands (at or below
   ac_s1 F = ac_sp F - 704). Nothing else differs. By                             (set A).
   THEN BY HAND: A_wisiteS's premise is the OUT-SLOT form (`sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32`; SPT
   is that fact here), the call of the hput-L site gives that site's new premise from it (one bullet), and the two
   `clear - ..` sets at the slot's footprint in the last branch keep SPT. *)
(* reloc14 1d6f07f3ac9c1dc24f38a374eb5d8eb3 *)
(* pc-inflate (          /        step (3): the want_inf site, WI_TAIL; r0           ): the proof of
   A_wisiteS.want_inf_siteA_stmt (r1) at the library representation LibRepA.librepA, the instance the arms run at.
   want_inf's walk is A_wantinfWA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - inflateInit2_: A_i2wStmt.inflateInit2_stmtA (Section hypothesis, pc-inflate's form (i) whole call);
   - dsl_note: A_nsiteS.note_siteA_stmt (Section hypothesis,       's), at librepA on a failed create and at
     A_hputLS.librepPendA on a good one;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (Section hypothesis, pc-inflate's), the pending
     representation introduced by A_hputLS.PEND_INTRO_A. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Strings.String.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_hsiteA A_hgetA A_ksiteA ArmKitM1A A_nsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_wantinfWA A_hputLS A_pendGA LibRepAP A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_wisiteA () := KReplay.lz_vm "##PhI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlI45stdpp9bitvector;definitions2bv00K!tR+7Numbers7BinNums1N02!sD=8positive!sKI3!ub<6option00I!udU7DslSpec6DState6dstate!vWX4Spec8AsanCtrl4aptrI8!t_XZlib2zt00!sf^4zobj!u>X!v1+VmRepA9aef_cellsC:!v2UD17b3DUA5DAImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!yw25Logic3and!|V\4Step8rw!v^%K!}cA2I!}cZCells4cell00K!sje4C!~R@7Z_to_bv!~U>Z!~0/!ub81C56Stdlib6ZArith6BinInt1Z3add!u;f2C!~jd9d_sched3!srialloc_n!uRf1!#4KZ6Prelim7zlength!|IV6Common3Dsl8DslBytes4byte!sre!vF%!w8$_ext!w:e5d_cfg!~382ex00!s@:q!s@4!z{,3nat00C!#:#;!vv&!sF13Nat3subK!s|@2!sEA1!yNf5!u/<3app!sC,5Lists7ListDef3mapI!~J?!#?K`5munch!siawmonoI!u6:6Forall!xD>4prod00!#4A;2le!#@/F1!v}=fstK!z+73and!~,X!us,B!#9T&_transportC<!#;Y\3Tr22Sp9A_wisiteADdisjoint_from_aboveW!vI<6of_natC!zk_:!uE%sizeI4!t6&9micromega:ZM!s1';!tK%!t-$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!zG=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!t?E3Op203K!uNA1!v5<8B!u#&C!x^@CZ!sT$Checker_soundK!#7k:1!w+=bool!#K}-!sF81!tZA=!tZ0C!yt<4fi!ts/!#6=51!u9:x!#3W3!s@%8eq_ind_r!~Ep?!}',_CB1W".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zleafA.   (* LibRepA revision 8 (zlib 1.4): the call's leaf *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.   (* LibRepA revision 8: the CARq / CARw steps *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** a shadow fact of application memory rides through a write to the stack (above the shadow band) *)
Lemma u8ro_shadow_keepW : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P < 2 ^ 47 -> Z.of_nat (length bs) <= 2 ^ 45 ->
  0x7fff7f800000 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  left. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** ... and through a write outside the shadow band (below it, or above its end) *)
Lemma u8ro_shadow_keepW2 : forall m m' lo hi P (bs : list byte),
  u8ro psegs m (shadow_of P) bs -> munch [(lo, hi)] m m' -> 0 <= P ->
  shadow_of P + Z.of_nat (length bs) <= SHB + 2 ^ 44 ->
  hi <= SHB \/ SHB + 2 ^ 44 <= lo -> u8ro psegs m' (shadow_of P) bs.
Proof.
  intros m m' lo hi P bs H MU HP HL HLO. eapply u8ro_transport; [exact H| exact MU|]. cbn [disjoint_from]. split; [| exact I].
  assert (SL : SHB <= shadow_of P)
    by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  lia.
Qed.

(** the shadow of an application range ends inside the shadow band *)
Lemma shadow_end_bandW : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  shadow_of P + Z.of_nat (nshz P len) <= SHB + 2 ^ 44.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** one dsl_u8 read moves only the program counter: mfA 1 *)
Lemma mfA_u8A : forall (d : DS), d_pc d <= d_fe d -> mfA 1 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** a range ending on a granule boundary that the runtime accepts has a zero shadow *)
Lemma shz_al_shz0W : forall m P len, 0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz psegs m P len -> shz0 psegs m P len.
Proof.
  intros m P len H0 H1 H8 (r & LAST & U). unfold shz0.
  destruct LAST as [-> | (R1 & R2)]; [| exfalso; Z.div_mod_to_equations; lia].
  unfold shz_bytes in U. pose proof (nshz_pos P len H0 H1) as NP.
  replace (nshz P len) with (Nat.pred (nshz P len) + 1)%nat by lia.
  rewrite repeat_app. exact U.
Qed.

Lemma land15W : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x H. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

(** every window-bits value want_inf passes is one inflateReset2 accepts *)
Lemma iwb_okW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_ok
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of (8 + bs) md).
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_ok, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_bits.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb].
  all: repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end.
  all: rewrite ?land15W by lia.
  all: split; [lia|].
  all: first [ (left; Z.div_mod_to_equations; lia) | (right; Z.div_mod_to_equations; lia) ].
Qed.

(** ... and lies in int range (inflateInit2_stmtA's premise) *)
Lemma iwb_rangeW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  -15 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of (8 + bs) md <= 47.
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb]; lia.
Qed.

(** a choice is below its bound *)
Lemma choiceDA_ltW : forall n (d : DS), (0 < n)%N -> (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n d) < n)%N.
Proof.
  intros n d Hn. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA d) as [b d1]. cbn [fst].
  destruct (N.eqb_spec n 0) as [E|E]; [lia| apply N.mod_lt; lia].
Qed.

Lemma choiceDA_sndW : forall n (d : DS), snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA n d) = snd (u8DA d).
Proof. intros n d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA. destruct (u8DA d). reflexivity. Qed.

(** the D-state bookkeeping of the create path: a read, the grant, the call's tick, the note *)
Lemma mfA_u8A0 : forall (d : DS), d_pc d <= d_fe d -> mfA 0 d (snd (u8DA d)).
Proof.
  intros d H. unfold u8DA.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma mfA_transW : forall k1 k2 (d d' d'' : DS), mfA k1 d d' -> mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 -> mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' MA MB H1 H2.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

(** two steps of one grade, the first ticking and the second printing *)
Lemma mfA_joinW : forall k (d d' d'' : DS), mfA k d d' -> mfA k d' d'' -> d_alloc_n d'' = d_alloc_n d' ->
  d_out_bytes d' = d_out_bytes d -> mfA k d d''.
Proof.
  intros k d d' d'' MA MB EA EO.
  pose proof MA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n1 E1] [r1 R1] _].
  pose proof MB as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ [n2 E2] [r2 R2] _].
  destruct MA, MB. constructor; try congruence; try lia.
  - exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - exists (r2 ++ r1). rewrite R2, R1, app_assoc. reflexivity.
Qed.

Lemma mfA_zgrantW : forall (d : DS) p t, d_pc d <= d_fe d -> mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma mfA_allocW : forall (d : DS) bl k, d_pc d <= d_fe d -> d_alloc_n d <= k <= d_alloc_n d + 1 ->
  mfA 1 d (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k H Hk. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma mfA_of_mfW : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Lemma vm_wf_allocW : forall (d : DS) bl k, vm_wf d -> 0 <= k < 2^31 -> vm_wf (sd_alloc_n (sd_blocks d bl) k).
Proof. intros d bl k W Hk. destruct W. constructor; cbn; assumption. Qed.

Lemma dinv_allocW : forall (d : DS) bl k, dinv d -> 0 <= k < 2^31 -> ids_ok bl k -> dinv (sd_alloc_n (sd_blocks d bl) k).
Proof.
  intros d bl k [W L Ar H0 BY ID] Hk IDS. constructor; cbn; try assumption. apply vm_wf_allocW; assumption.
Qed.

Lemma NoDup_app_disjW : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) ->
  List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|].
  inversion N1 as [|? ? NI N1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** the grants' ids join the table's: fresh, distinct, below the new tick count *)
Lemma ids_ok_growW : forall (nb bl : list (N * (aptrA * Z))) n k, ids_ok bl n ->
  (forall b, In b (map fst nb) -> n <= Z.of_N b < k) -> List.NoDup (map fst nb) -> n <= k -> ids_ok (nb ++ bl) k.
Proof.
  intros nb bl n k [FB DB] NBI NBD Hk. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (NBI (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FB]. cbn. intros x Hx. lia.
  - rewrite map_app. apply NoDup_app_disjW; [exact NBD| exact DB|].
    intros x Hx Hy. pose proof (NBI x Hx) as H1. apply in_map_iff in Hy as (y & <- & Hy).
    rewrite Forall_forall in FB. pose proof (FB y Hy). lia.
Qed.

(** the bytes of want_inf's note *)
Lemma mod64_mod32W : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl_hput's D-state step: its slot read, the victim's destructor (blocks only) and the new table *)
Lemma mfA_hputW : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8DA dA))) dk -> d_pc dA <= d_fe dA ->
  mfA 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC. pose proof (mfA_u8A0 dA PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mfA_transW; [exact M| | lia| lia].
  destruct M. rewrite E. unfold hclr. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** the length of a decimal rendering (DU/Sp/U_fr_note's three lemmas, copied so the closure stays small) *)
Lemma udigits_aux_lengthW : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthW : forall v, (1 <= length (DslBytes.udecZ v) <= 24)%nat.
Proof.
  intros v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (DslBytes.udigits_aux v 24) with (if v =? 0 then [] else DslBytes.udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthW 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthW : forall v, (1 <= length (DslBytes.sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold DslBytes.sdecZ. pose proof (udecZ_lengthW (- v)). pose proof (udecZ_lengthW v).
  destruct (v <? 0); cbn [length]; lia.
Qed.

(** want_inf's note line, its length and its bytes (DU/Sp/A_wantinfT.wi_line) *)
Definition wi_lineW (wb rc : Z) : list Z :=
  DslBytes.s "want_inf wb=" ++ DslBytes.sdecZ wb ++ DslBytes.s " rc=" ++ DslBytes.sdecZ rc ++ nl.
Lemma wi_line_lenW : forall wb rc, 1 <= zlength (wi_lineW wb rc) <= 239.
Proof.
  intros a b. unfold wi_lineW, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_lengthW a) as L1. pose proof (sdecZ_lengthW b) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (DslBytes.sdecZ a). generalize dependent (DslBytes.sdecZ b). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma wi_line_bytesW : forall wb rc, Forall (fun ch => 0 <= ch < 256) (wi_lineW wb rc).
Proof.
  intros a b. unfold wi_lineW, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma vnote_alloc_nW : forall l (d : DS),
  d_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true l d) = d_alloc_n d.
Proof.
  intros l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA.
  destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity.
Qed.

(** a store window above [B] misses every range below it *)
Lemma disjoint_from_aboveW : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

(** r2 speed (         ,     ): the size of one CB cell without unfolding Nat.add over a unary 4096 *)
Lemma cells_size_CB1W : forall n x, cells_size [CB n x] = n.
Proof. intros n x. cbn [cells_size csize]. apply Nat.add_0_r. Qed.

(**          's cells ride through stores above the image *)
Lemma aef_cells_munchW : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrA.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_wisiteA ()) [] "#&GOp%1p%2p'2g0000S10g000PO1g001QS11g0024S12g002RS13Q!s%1g0037S14O1O1S15O1S16O1S17!s7%8O1S19!st$3\Q11Q12Q!sG%:O1S1;O1pB1!tF$<Q1<g004>g005IS1=g006OS1>g007OS1?O3g008QS1@Q1>Q1?g009]S1Ag00:eS1Bg00<2S1Cf2f0O7g00==S1Dg00=XS1EQ1Af3Q!sL$>]S1Fg00?=S1Gg00@Ag00AES1HQ1:g00AkS1IQ!uI$2!u0$BIS1JQ1GO1O3S1KO4Q1DQ!sy&g00BiS1LQ1BQ1IQ!ux%MO2S1NQ1FQ!t/$CFS1OQ1HQ19g00DJS1PQ1=!u<%f1O4O2O1!sS%Q!sN-EVS1Q!sN6!tX'O3!tW0Q!tR,7O1S1RO2S1S!tR+FbS1T!t&+GfS1Ug00HmS1Vg00J9S1Wg00KJS1X!tB11O2!tF24g00LRS1YQ10Q1;O1S1ZQ1ZQ!w3$LlS1[g00MFS1\g00MeS1]Q1;f0O2S1^g00NES1_g00N\S1`Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00O;O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$>S1aQ1]Q1VQ1WQ!%a3-2O4O1S1bO2O2O3!%bE%4Q1C!%b2'OZS1cQ1ag00P^S1dQ1;g00Q;S1eg00QWS1fQ1;Q1HQ!%fl$gQ1bO4f0O3O2!%b--O2i204restpB0120!t@$2g00R5S1hf5f4f3O3g00S8S1iQ1Af5f4!s7$T;S1jg00T\Q1fQ1fO2S1kQ1kg00U<S1lQ1IQ!%i%3!s%8g00UXS1m!s4$m!s%'!sF+m!%g6$!vP&nO1!s$GS1og00V=!tj%!un%i212iv!u^$1S1pf7O3Q!%iH&Q1AQ1BQ1Cf6f5O7!%j8$!s+/f0!wM&5!sN$!%hX/6Q!%h@&!%gk'Q!%h6-4!%h67Q!%h1-4!%h1@6Q!%gv&Q!%gq&Q1U!yP64!%g]8Q1YQ!%gP&Q1[Q1\Q1^Q1_Q!z@;5!z@%q!z@07!z@+Q!z;$Q!z6$Q1eQ!z+&gQ1q!y|9!yt/!uM,7!vWB5!vWE5!vWA7!vW=q!vEf6!vE%r!vE08!vEFr!vECQ1hf9f8!zc%!}/$9f8O3Q1jQ1kQ1pf;!z|8:f9!z|@9!w8B7!w8E7!w8A:!ziK8!zij9!wJ%s!wJ0;!wJFs!wJED!su,!uK;s!u9f:!u9%t!u90<!u9Ft!u9AQ1hf=f<!yB%!y[$=f<!y[/?!y[8>f=!y[@=!xQK;!xQj=!v>%u!v>0?!v>Fu!v>C!tWR>!tW%v!tW0@!tWFv!tW?Q1hfAf@!wT%!wm$Af@!wm/C!wm8BfA!wm;!uGL@!uG%w!uG0B!uGFw!uG9!tF-]Q1;f1O2!tM?A!tM%x!tM0C!tMFxO4f1!tM3Q1hfEfD!vM%!vf$EfD!vf/G!vf8FfE!vf;!u@-3!u@AC!{Q+!u='F!u=F!sj1D!sj$4f4!uO7HfGfF!uO+H!uB%!uO'JO3g00VZS1y!tL&I!#B^0m!s+-3!#BA,m!#BP0!s+%!#BB,S1zO!#BE?{!#AB1IQ1LQ1{Q!&&g$|!#9b>H!#9bDH!#9b4S1}O4S1~!tA6RO2S20!#4HGH!z7$2!#4K3S22O4S23!~xTI!sw%4!xq0J!wK-m!s/7!w</!w/A25!ybB24!#3i>S26O2S27O2S28O2g00W5S29Q1AfKfJfI!v^$KfDf2f1g00XES2:fKQ1{g00YgS2;g00ZGS2<Q1K!t^%=Q1of0Q1Jg00[OS2>O1Q10Q2>O1g00\;S2?Q1f!s3%YS2@!s3']7S2Ag00][S2B!s;'^FS2Cg00^eS2DQ2Dg00_ES2Eg00_eS2FQ1fg00`PS2G!s1%a3S2H!us${O2S2IQ!s4&!&2['3g00aVS2J!s@'oO2S2KO4g00b=S2LO7g00b]Q!tS&Q2EO2S2Mg00c?f0f2g00d1g00dKS2Ng00dkS2OO2Q1[Q!s6$eKf0f2O2Q2OO3dg00f7!ti%fVf!wA$S2Pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q1l!{1'!u>'!u-$f0i257__arith!sQ$5!sQ,2=!sL&eO6O:Q1yQ1~Q28Q!xK0|Q1}f@f2f1Q!xF%|Q2;Q2<Q1}!x<%Q!x<'Q!x7/Q!x2&Q!x,&Q2A!vN,CQ!wq$Q2EQ!wg$Q!wb$!s+'!wX+M!{v$!we,6O1S2!}`$SO3Q2JQ2KO4Q2LO7Q2MQ2P!vJ%!v>%!v51|Q2R!v0+!u}1|Q2Q!u}323Q27!u}020Q22f<!u},20!u}&22!u}%T!u}|R!u}%!ujR20!uj<20Q2T!uj/g00g4Q1ZQ26f8!xv$!#:\,8!#:\12!#:J0IQ!#3fD1O4f8O3S2U!#3i-S2VO4f4!w-15Q2Vf3!w--5!w-'VO1S2WO1!w-$g00gN!tr$a!s+$!uN%5Q2;f0!{c+i261npB0126!w^h!wU$25O2!zR-!#W;48!#6}2X!x-%!x%N5Q2X!x%32Wg00glQ1aQ2UO2O6O6O:O4!s$'!#@'5IfHO7ei272FW!u|$7i282WM!s2$8i292MU!s2$9i2:2E4!s2$:i2;2RL!s2$;f1f0O2n211100001012!s/$00i2<1H!sK$<!#8t$!sQ%i2=1xn20!sV-12=000!sQ%i2>2E3!s2$>!t&'0!t&4!sR'?2E!#9y$?!tV=!sR'@2E1!s2$@!s~EA1d!s1$Ai2B2m'!s2$Bi2C1m!s1$Ci2D1!vO%Do").
Qed.

(** the number of shadow bytes of a range in application memory is small *)
Lemma nshz_smallW : forall P len, 0 <= P -> 0 < len -> P + len <= 2 ^ 47 -> Z.of_nat (nshz P len) <= 2 ^ 45.
Proof.
  intros P len H0 H1 H2. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the note site OPENED (      's A_nsiteSo.note_siteAo_stmt         ,           FIT       ): MemInvAo in and out at the
    caller's LA / LBL / errv, so dsl_hput after the note keeps the entry arena writable *)

Section WisiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the runtime contract dsl_zalloc's zeroing runs *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst): the library before the new stream's grant is kept
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** inflateInit2_stmtA states the new stream at the concrete representation (ZiRepA.srep_infA), the instance the arms
      run at; at that instance this is the identity *)
  Hypothesis SRINF : forall m L HA pv z st,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st -> srep_infA m L HA pv z st.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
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
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (* r2 (         ): the placed A_pendGA / A_pendCloseA (         ) and PenvKeepA (         ) state ACI_BUFH's end as
     stdout's buf + 0x428, the law AsanLawsA_r2.aci_bufh_lawA_r2 (and this Section) as (AddrA.d_stdin__buf + 0x20); on r2
     the two are equal, so this hypothesis gives theirs. (Their ACI_RSEG is the law's seg1_lo form since their
     republish, placed in l0bj; the ACI_RSEG_RI bridge for the old ReInitialize + 0x170 form is gone.) *)
  Lemma ACI_BUFH_SO : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdout__buf + 0x428) <= snd iv.
  Proof. destruct ACI_BUFH as (iv & I & L & H). exists iv. split; [exact I| split; [exact L| lia]]. Qed.
  (** the calls' contracts *)
  Hypothesis I2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.inflateInit2_stmtA AI RESV.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the note at the pending library, OPENED (A_nsiteSo: dsl_hput then keeps the entry arena) *)
  Hypothesis NOTE_P : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" inflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_minvA.minvc_close_armA with the opened invariant's witnesses kept (as A_ksiteA.minvo_frameK), for a step that
      also moved V's cells and the D-state's read fields *)
  Lemma minvo_closeW : forall F RNG (d d' : DS) s m m' W S (c c' : vmc) LA LBL errv,
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W S -> scr_ivsA LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAo LIB hp AI glob_shzA F RNG d' s m' c' LA LBL errv.
  Proof.
    intros F RNG d d' s m m' W S c c' LA LBL errv MO AOK MU WM WA SI MI' ST' SO' SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN.
    pose proof (ll_frameA _ _ LAWS) as LR_FRAME. pose proof (ll_vmA _ _ LAWS) as LR_VM.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_frame_armA; try eassumption.
             intros b Hb; exact Hb. }
    split; [exact SCR'|].
    split. { fold (LBa F LA LBL). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.AHEAP_frame_armA; eassumption. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.librep_frame_armA; try eassumption.
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.arena_chain_blocks_ofA. exact CH. }
    split. { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
               by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.aef_cells_frame_armA; eassumption).
             unfold aef_cells in *. rewrite EC, ES, EN. exact AEF'. }
    split; [exact SO'|].
    split. { rewrite EP. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { rewrite EC. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.bytes_at_blk_frame_armA; try eassumption;
             unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.errno_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.astdout_ptr_cells_frame_armA; eassumption|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rauxv_ok_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.rt_cells_frame_armA; eassumption|].
    split; [exact SZ'|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.shz0_V_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.glob_shz_frame_armA; eassumption|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.vhull_okA_mono;
            [exact VH| exact WM| fprf]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_m_frame_armA; eassumption| exact PENr].
  Qed.

  (** a block of the callers' list is apart from a block placed after it in the heap's list (NoDup) *)
  Lemma blk_apart_newW : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b lb ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the opened invariant at another representation of the library, the rest kept *)
  Lemma minvo_swapW : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG d s m c LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> L2 m d (pws c) LA LBL ->
    MemInvAo L2 hp AI glob_shzA F RNG d s m c LA LBL errv.
  Proof.
    intros L1 L2 F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) L2'.
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj L2' REST))))))).
  Qed.

  (** ... and from every block of the list around it *)
  Lemma blk_apart_in2W : forall L RNG st m (lb rest : list ablk3) fk (b nb : ablk3),
    AHEAPa L RNG st (map to_ablock (lb ++ nb :: rest) ++ fk) m -> In b (lb ++ rest) ->
    ab3_addr b + ab3_size b <= ab3_addr nb \/ ab3_addr nb + ab3_size nb <= ab3_addr b.
  Proof.
    intros L RNG st m lb rest fk b nb HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    rewrite map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
    pose proof (NoDup_remove_2 _ _ _ ND) as NI.
    assert (NE : to_ablock b <> to_ablock nb).
    { intros E. apply NI. apply in_app_or in Hb as [Hb|Hb].
      - apply in_or_app. left. rewrite <- E. apply in_map. exact Hb.
      - apply in_or_app. right. apply in_or_app. left. rewrite <- E. apply in_map. exact Hb. }
    assert (I1 : In (to_ablock b) (map to_ablock (lb ++ nb :: rest) ++ fk)).
    { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
        [left; exact Hb| right; right; exact Hb]. }
    assert (I2 : In (to_ablock nb) (map to_ablock (lb ++ nb :: rest) ++ fk))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA I1 I2 NE) as [D|D];
      destruct b as [[pb Ab] kb]; destruct nb as [[pn An] kn]; cbn in D; unfold ab3_addr, ab3_size; cbn [fst snd]; lia.
  Qed.

  (** the library at one header map through a store that misses its blocks, dsl.c's statics and their shadow *)
  Lemma libx_munchW : forall W m m' (d : DS) ps LA LBL HA,
    librepAx srep_defA srep_infA trepA tfpA m d ps LA LBL HA -> munch W m m' -> wmono psegs m m' ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) -> outside W a) ->
    librepAx srep_defA srep_infA trepA tfpA m' d ps LA LBL HA.
  Proof.
    intros W m m' d ps LA LBL HA LX MU WM OUT.
    destruct REPL as (SDF & SIF & _ & _ & TRF & TFP & _).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_frame_genA
      with (Sx := fun a => A_DSLC_LO <= a < A_DSLC_HI) (m := m).
    all: first [ exact SDF | exact SIF | exact TRF | exact TFP | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.statics_rngA_dslc
               | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.ihdr_rangeA_dslc | exact LX | idtac ].
    intros a Ha HP. split; [apply MU; rewrite wa_unsigned by lia; exact (OUT a Ha HP)| apply WM].
  Qed.

  (** r2 speed (         ,      (4)): want_inf_siteA's granted-path tail from the note on (want_inf's dsl_note, the rc
      branches, the hput and the return), split off as a Section lemma so the main Qed is under the gate (STUB bisection:
      this region was 0.73 s of the 2.7 s main Qed). Statement generated by                                      from a
      Show dump at the cut (premises = the hypotheses the tail names, in context order); the context's local
      definitions (q, c2, d2, c3, wb, d3) are let-binders (x : T := body), as at the cut (a subst + set restore made this
      Qed 105 s u); the proof is the tail's text verbatim *)
  Lemma want_inf_tail_noteW :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (sp : Z)
      (flo : list cell)
      (fhi : list cell)
      (hv0 : word)
      (x1 : word)
      (x8 : word)
      (x9 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F)
      (SPT : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (64 + 64 + 32768) <= sp)
      (HNS : hn = 0 \/ hn = sp + Z.of_nat (cells_size flo))
      (HN8 : Z.of_nat (cells_size flo) mod 8 = 0)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (FRB : 0 <= sp /\ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64)
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_INF d = (None, d1))
      (WF1 : vm_wf d1)
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_INF = None)
      (VT : V_A F + 648 <= ATOP)
      (VIMA : AddrA.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (DJF : forall A n : Z, A + n <= sp - 64 \/ sp <= A -> disjoint_from [(sp - 64, sp)] A n)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + 648 <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + 648 <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (LOA : 140735332483072 <= sp - 64)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (DI1 : dinv d1)
      (VBAND : V_A F + 648 <= 2147446784 \/ 17594333495296 <= V_A F)
      (s2 : PStateA)
      (RNG2 : footprint)
      (m3 : mem)
      (p : aptrA)
      (A : Z)
      (LIVE : d_live d1 + (16 + 112) <= 4194304)
      (c2 : vmc := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112))
      (d2 : DS := A_zallocA.zgrantA d1 p (16 + 112))
      (WF3 : vm_wf d2)
      (HP3 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3)
      (q : Z := A + 16)
      (SOE3 : psa_so s2 = psa_so s)
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None)
      (B1 : (u8DA d2).1 = u8_val c2 (to_bytes (d_prog d2)))
      (W4 : vm_wf (u8DA d2).2)
      (B2 : (u8DA (u8DA d2).2).1 = u8_val (set_pc c2 (u8_pc c2)) (to_bytes (d_prog (u8DA d2).2)))
      (BK : AddrA.img_hi <= A /\ A + (16 + 112) <= 2147446784 \/ 17594333495296 <= A /\ A + (16 + 112) <= ATOP)
      (BN0 : 0 <= 16 + 112)
      (BTOP : A + (16 + 112) <= ATOP)
      (B16 : A mod 16 = 0)
      (INQ : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 16 + 112 |} (LBa F ((p, A, 16 + 112) :: LA) LBL))
      (QPOS : 0 < q)
      (QAL8 : q mod 8 = 0)
      (QBAND0 : AddrA.img_hi <= q /\ q + 112 <= 2147446784 \/ 17594333495296 <= q /\ q + 112 <= ATOP)
      (PLP2 : 0 < zlength (d_prog d2))
      (VIMA3 : AddrA.img_hi <= V_A F)
      (PLP3 : 0 < mv_prog_len c2)
      (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F)
      (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64)
      (PR3 : 0 <= mv_prog c2 /\ mv_prog c2 + mv_prog_len c2 <= 2 ^ 47)
      (m5 : mem)
      (c3 : vmc := A_wantinfWA.wiA_v2 c2)
      (wb : Z := A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2)))
      (EWB : ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 d2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).1 = wb)
      (d3 : DS := (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).2)
      (KB3 : d_blocks d3 = d_blocks d)
      (KN3 : d_alloc_n d3 = d_alloc_n d)
      (KS3 : d_sched32 d3 = d_sched32 d)
      (KC3 : d_cfg d3 = d_cfg d)
      (KP3 : d_prog d3 = d_prog d)
      (KH3 : d_h d3 = d_h d)
      (KT3 : d_t d3 = d_t d)
      (KA3 : d_arena d3 = (p, 16 + 112) :: d_arena d)
      (KB32 : d_blocks d3 = d_blocks d2)
      (KN32 : d_alloc_n d3 = d_alloc_n d2)
      (KS32 : d_sched32 d3 = d_sched32 d2)
      (KC32 : d_cfg d3 = d_cfg d2)
      (KP32 : d_prog d3 = d_prog d2)
      (KH32 : d_h d3 = d_h d2)
      (KT32 : d_t d3 = d_t d2)
      (KA32 : d_arena d3 = d_arena d2)
      (ED3 : d3 = (u8DA (u8DA d2).2).2)
      (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF5x : vm_wf d3)
      (OB : forall b : ablk3, In b (ac_lb F ++ LA ++ LBL) -> (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b) /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b) /\ ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP)
      (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5)
      (WM35 : wmono psegs m3 m5)
      (OUT35 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] a)
      (HAo : Z -> option Z)
      (HL4 : (4 <= length LA)%nat)
      (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      (SDF : SREP_DEF_FRAME_A srep_defA)
      (SIF : SREP_INF_FRAME_A srep_infA)
      (TRF : TREP_FRAME_A trepA tfpA)
      (TFP : TREP_FP_A trepA tfpA)
      (TRA : TREP_ARENA_A trepA tfpA)
      (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d3 s2 m5 c3 ((p, A, 16 + 112) :: LA) LBL errv)
      (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (map to_ablock (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) m5)
      (VS5 : exists vk : Z, u8ro psegs m5 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256)
      (CHO8 : ((A_hsiteA.choiceDA 8 d2).1 < 8)%N)
      (CHO5 : ((A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 d2).2).1 < 5)%N)
      (WBR : -15 <= wb <= 47)
      (NQ : nshz q 112 = 14%nat)
      (USP : bv_unsigned (wz (sp + -64)) = sp + -64)
      (os : option inflate_state)
      (zr : ZRet)
      (dI : DS)
      (sI : PStateA)
      (RNGI : footprint)
      (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNGI)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (b1 : word)
      (b2 : word)
      (b3 : word)
      (b4 : word)
      (b5 : word)
      (b6 : word)
      (b7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FRI : bvmap 5 word)
      (fcI : bv 32)
      (mI : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM0I : frm0 fcI)
      (EDI : dI = sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) (d_alloc_n dI))
      (DAN : d_alloc_n d3 <= d_alloc_n dI <= d_alloc_n d3 + 1)
      (NBI : forall b : N, In b (map fst nb) -> d_alloc_n d3 <= Z.of_N b < d_alloc_n dI)
      (NBD : List.NoDup (map fst nb))
      (LBRI : lbl_relA nb NL)
      (HPI : AHEAPa (ac_L F) RNGI (psa_m sI) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ NL ++ LBL) ++ ac_fk F) mI)
      (SOI : psa_so sI = psa_so s2)
      (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI dI)
      (MII : mem_inv psegs mI)
      (RTI : RtCellsA.rt_cellsA mI)
      (STI : stk psegs mI (ac_lo F) (sp + -64))
      (KEEPI : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -64))) a -> ~ A_i2wStmt.i2wX q a -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (RES : match os with | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blksA ist) /\ ZiRepA.srep_infA mI (bmapA (nb ++ d_blocks d3) (NL ++ LBL)) HAo q (zr_strm zr) ist /\ is_head ist = 0 /\ InflateCarDef.CAR ist | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegs mI q A_i2wStmt.fresh_zstreamA /\ zs_msg (zr_strm zr) = MSG_NULL end)
      (LEAFI : A_zleafA.tleafA (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} wb) d3 s2) (ITree.Exc.Ok (os, zr, dI, sI)))
      (FPLEt : AFpZone.fpk (ac_L F) RNG RNGI)
      (KST : forall a : Z, sp + -64 <= a < 2 ^ 47 -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi))
      (FRWI : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp mI (wz 0)),
    implMDA RNGI ((znote psa_so set_so_psa (DslBytes.s "want_inf wb=" ++ sdecZ wb ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some st => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_INF (Some (ZO_inf (zr_strm zr) st)) (wb + WB_BIAS);; ret (Some (slot, wb + WB_BIAS, zr_strm zr, st)) else ret None | None => ret None end) dI) sI (fun (r : option ZArmsGen.infh * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => AFpZone.fpk (ac_L F) RNG RNG' /\ A_wisiteS.wiA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms') (MS (mkR (wz A_wantinfWA.A_WI_RET_I2) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz (V_A F)) (wz wb) x20 (wz SHB) x22 x23 x24 x25 x26 x27 u3 u4 u5 u6) FRI (wz A_wantinfWA.A_WI_RET_I2) fcI None mI (seg_rom psegs)).
  Proof.
 intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM FSZ SPT SP16 SPLO HNS HN8 RA2 A32 ALO ALS AAB AB47 FR32 TOP VFK VIM VAB FSTK FSTKS FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE DI1 VBAND s2 RNG2 m3 p A LIVE c2 d2 WF3 HP3 q SOE3 PR03 WR03 B1 W4 B2 BK BN0 BTOP B16 INQ QPOS QAL8 QBAND0 PLP2 VIMA3 PLP3 VQ QBAND PR3 m5 c3 wb EWB d3 KB3 KN3 KS3 KC3 KP3 KH3 KT3 KA3 KB32 KN32 KS32 KC32 KP32 KH32 KT32 KA32 ED3 REL5 WF5x OB MU35 WM35 OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h HP5 VS5 CHO8 CHO5 WBR NQ USP os zr dI sI RNGI FPLEI u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES LEAFI FPLEt KST FRMI FRWI.
 pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        (* ==== s4 = rc; dsl_note(V, "want_inf wb=%d rc=%d\n", wb, rc) (A_wantinfWA.wi_noteA) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_noteA.
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia
                             | (rngkx FPLEt FSTKk) ]
             end.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        fold (wi_lineW wb (zr_rc zr)).
        (* ---- the arm-level preservation and the callers' writability through the hooks, the reads and the call ---- *)
        assert (NXA : forall a, (A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648
                                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
                       ~ aclientA AI F (winVA F) a).
        { intros a XA HC. unfold aclientA in HC.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in XA.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - clear - XA H1 BK VT ALO AL ALS. lia.
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & O2 & O3 & _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - XA Hr O1 O2 O3. lia.
          - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
              as (B0 & _ & BB).
            assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
            { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3) as ND.
              unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.nodup_app_disjA; [exact ND| | exact Hb].
              apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
              apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INQ NE)
              as [DJ|DJ]; cbn in DJ;
              unfold winVA, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in NWa, B0;
              clear - XA Hr DJ NWa B0; lia.
          - destruct Hi as (iv & Hiv & Hr).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
            unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA. clear - XA Hr HI NA BK VIM. lia.
          - assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                            (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              Z.div_mod_to_equations. lia. }
            unfold SHB in SB. clear - XA SB BK VBAND. lia. }
        assert (PR35 : presFA AI F (winVA F) m3 m5).
        { intros a Ha HC. split; [| apply WM35]. apply MU35. rewrite wa_unsigned by lia. cbn [outside].
          assert (N1 : ~ (A <= a < A + (16 + 112))) by (intros X; exact (NXA a (or_introl X) HC)).
          assert (N2 : ~ (V_A F <= a < V_A F + 648)) by (intros X; exact (NXA a (or_intror (or_introl X)) HC)).
          unfold q. clear - N1 N2. repeat split; lia. }
        assert (PRI5 : presFA AI F (winVA F) m5 mI).
        { intros a Ha HC.
          assert (NXa : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.i2wX q a).
          { intros [X|X].
            - unfold fp_strmA, q in X. assert (XA : A <= a < A + (16 + 112)) by (clear - X; lia).
              exact (NXA a (or_introl XA) HC).
            - exact (NXA a (or_intror (or_intror X)) HC). }
          pose proof HC as HC'. unfold aclientA in HC'.
          destruct HC' as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - apply KEEPI; [exact Ha| left; rewrite USP; clear - H1 SPLO ALS FSZ; lia| exact NXa].
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists (to_ablock bq). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left; apply in_or_app; left; exact Hb.
            + destruct bq as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists bq. split; [apply in_or_app; right; exact Hb| exact Hr].
          - apply KEEPI; [exact Ha| right; left; exact Hi| exact NXa].
          - destruct Ha' as [X|(bq & Hb & Hr)].
            + apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
              split; [left; clear - X ALO AL ALS; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of].
            + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
              * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP5
                            (in_or_app _ _ _ (or_intror Hb)) HPI (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
                split; [exact E| intros _; exact W].
              * apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
                split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
                symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.shad_shadow_of. }
        assert (WR0I : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mI (wa a) <> None).
        { intros a Ha HB W. apply (WR03 a Ha HB) in W. apply WM35 in W.
          destruct HB as (b & Hb & Hr).
          assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
          pose proof (OB b Hb') as (O1 & _ & O3 & _).
          refine (proj2 (KEEPI a Ha _ _) W).
          - right; right; left. exists (to_ablock b). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left.
              apply in_app_or in Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb| apply in_or_app; right; right; exact Hb].
            + destruct b as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - intros [X|X].
            + unfold fp_strmA, q in X. clear - X Hr O1. lia.
            + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in O3. clear - X Hr O3. lia. }
        (* ---- the D-state: a read, the grant, two reads (grade 0), the call's tick (grade 1) ---- *)
        assert (MF03 : mfA 0 d d3).
        { pose proof (vw_cur _ WF1) as (_ & PCa & _). pose proof (vw_cur _ WF3) as (_ & PCb & _).
          pose proof (vw_cur _ W4) as (_ & PCc & _).
          assert (MFa : mfA 0 d d1) by (rewrite ED1; apply mfA_u8A0; exact PCFE).
          assert (MFb : mfA 0 d1 d2) by (apply mfA_zgrantW; exact PCa).
          assert (MFc : mfA 0 d2 (snd (u8DA d2))) by (apply mfA_u8A0; exact PCb).
          assert (MFd : mfA 0 (snd (u8DA d2)) d3) by (rewrite ED3; apply mfA_u8A0; exact PCc).
          change (mfA (0 + (0 + (0 + 0))) d d3).
          eapply mfA_transW; [exact MFa| eapply mfA_transW; [exact MFb| eapply mfA_transW; [exact MFc| exact MFd| lia| lia]
                                                            | lia| lia]| lia| lia]. }
        assert (OB3 : d_out_bytes d3 = d_out_bytes d).
        { pose proof MF03 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O _ _ _ _]. clear - O. lia. }
        assert (DI3 : dinv d3).
        { rewrite ED3. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]. }
        assert (AN3 : 0 <= d_alloc_n d3 /\ d_alloc_n d3 + 1 < 2^31).
        { pose proof (vw_alloc_n _ WF5x) as AN. pose proof ROOM as (_ & RM & _). rewrite KN3 in AN |- *.
          unfold ARM_TICKS_MAX in RM. clear - AN RM. lia. }
        pose proof (vw_cur _ WF5x) as (_ & PC3 & _).
        assert (LVM : forall HA m0 (e e' : DS) ps LA0 LBL0, librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA ->
                  d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e ->
                  librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA).
        { intros HA0 m0 e e' ps LA0 LBL0 H Eh Et Eb _.
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 e e' ps LA0 LBL0 HA0
                   H Eh Et Eb). }
        destruct os as [ist|].
        2: {
          (* ======== inflateInit2_ failed: the note at the library, return 0 ======== *)
          destruct RES as (RCN & -> & -> & FRZ & _).
          cbn [app] in EDI.
          assert (FI : d_arena dI = d_arena d3 /\ d_t dI = d_t d3 /\ d_prog dI = d_prog d3 /\ d_cfg dI = d_cfg d3
                       /\ d_h dI = d_h d3 /\ d_blocks dI = d_blocks d3) by (rewrite EDI; repeat split; reflexivity).
          destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
          assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) dI c3) by (rewrite EDI; exact REL5).
          assert (WFI : vm_wf dI) by (rewrite EDI; apply vm_wf_allocW; [exact WF5x| clear - DAN AN3; lia]).
          (* the invariant after the failed call (A_pendCloseA.plain_closeA_fpk), back at the library *)
          assert (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNGI dI sI mI c3
                          ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.plain_closeA_fpk
              with (d0 := d1) (d := d3) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -64).
            all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                       | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                       | exact ACI_BUFH | exact ACI_BUFH_SO | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                       | exact MO5h | exact LXo5 | idtac ].
            all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                       | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb
                       | (rewrite KT32; reflexivity) | (rewrite KH32; reflexivity) | (rewrite KB32; reflexivity)
                       | (rewrite <- app_assoc in HPI; exact HPI)
                       | lazymatch goal with
                         | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                         | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                         | |- _ <= ac_sp _ => clear - FSZ; lia
                         end
                       | idtac ].
            intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite USP, <- app_assoc; exact HC| exact NX]. }
          assert (MCI : MemInvAc LIB hp AI glob_shzA F RNGI dI sI mI c3).
          { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNGI dI sI mI c3)).
            exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. eapply minvo_swapW; [exact MOI|].
            pose proof MOI as (_ & _ & _ & _ & _ & _ & LRI & _). exists HAo. exact LRI. }
          assert (OBI : d_out_bytes dI = d_out_bytes d) by (rewrite EDI; exact OB3).
          (* ==== dsl_note at the library ==== *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (NOTE_L F RNGI dI sI mI c3 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb
                      (wi_lineW wb (zr_rc zr))
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i wb;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_FMT (sp + -64) []);
              [ exact AOK
              | fpAk FPLEt; [ exact FP]
              | exact MCI | exact SF0 | exact SF3
              | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
              | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
              | clear - SP16; Z.div_mod_to_equations; lia
              | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
                clear - SPLO ALS ALO AL FSZ AAB AB47; lia
              | vm_compute; reflexivity
              | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app]; split; [| split; [| exact I]];
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
                (split; [clear - WBR RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32W])
              | unfold wi_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_want_inf; clear - WBR RCR; lia
              | vm_compute; reflexivity
              | apply wi_line_lenW
              | apply wi_line_bytesW
              | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
              | exact FRM0I ]. }
          cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
          destruct PON as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRM0N
                           & EdN & MCN & PRN & MUN & WMN & KPN).
          cbn [snd] in EdN. subst dN.
          rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE)
            by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE; cbn; lia).
          cbv beta iota.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
          destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN _ sN mN _) MCN) as (LAN & LBLN & errvN & MON).
          pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & STKN & _).
          (* the note keeps every byte at and above its sp *)
          assert (KN : forall A0 cs, rw_cells psegs mI A0 cs -> sp + -64 <= A0 -> rw_cells psegs mN A0 cs).
          { intros A0 cs RC HA0. pose proof (rw_cells_bound _ _ _ _ RC) as RB.
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
            intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
              [apply KPN; clear - Hx HA0 RB; lia| apply WMN]. }
          assert (STN : stk psegs mN (ac_lo F) (sp + -64)).
          { destruct (stk_split psegs mN (ac_lo F) (sp + -64) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [S _].
            exact S. }
          assert (FRWN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp mN (wz 0)).
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in *. apply KN; [exact FRWI| clear - FSZ; lia]. }
          assert (RCN0 : bv_unsigned (wz (zr_rc zr)) <> 0).
          { rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). unfold Z_OK in RCN.
            clear - RCN RCR. Z.div_mod_to_equations. lia. }
          fptr_as FPLEt FPLEN FPLEtN.
          (* ==== rc != Z_OK: return 0 (A_wantinfWA.wi_rcbadA) ==== *)
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_rcbadA.
          all: lazymatch goal with
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
               | |- _ => first [ exact RCN0 | exact STN | exact FRWN | exact MIN
                               | (rngkx FPLEtN FSTKk)
                               | idtac ]
               end.
          all: try (clear - ALS SPLO; lia).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [fptr; [exact FPLEt| exact FPLEN]|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
          do 14 eexists. exists FRN, fcN, mN. eexists. exists 0, hv0.
          split; [reflexivity|]. split; [exact FRM0N|]. split; [exact MCN|].
          split; [apply KN; [exact FRMI| clear - FSZ; lia]|].
          split.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5| exact PRN]. }
          assert (DII : dinv dI).
          { rewrite EDI. apply dinv_allocW; [exact DI3| clear - DAN AN3; lia|].
            eapply ids_ok_mono; [exact (di_ids _ DI3)| clear - DAN; lia]. }
          assert (PCI : d_pc dI <= d_fe dI) by (rewrite EDI; exact PC3).
          pose proof (wi_line_lenW wb (zr_rc zr)) as LLI.
          split.
          { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
              with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv; [clear - LLI; lia| | exact DII].
            rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
          split.
          { assert (MFI : mfA 1 d dI).
            { change (mfA (0 + 1) d dI). eapply mfA_transW; [exact MF03| | lia| lia].
              rewrite EDI. apply mfA_allocW; [exact PC3| clear - DAN; lia]. }
            assert (MFN : mfA 1 dI (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)).
            { apply mfA_of_mfW.
              change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
                with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf; [clear - LLI; lia| exact PCI]. }
            eapply mfA_joinW; [exact MFI| exact MFN| apply vnote_alloc_nW| exact OBI]. }
          split; [intros a Ha HB W; apply WMN; exact (WR0I a Ha HB W)|].
          split; [reflexivity| intros _; reflexivity]. }
        (* ======== Z_OK: the new stream pends, the note at the pending library, dsl_hput, the return ======== *)
        destruct RES as (RCOK & PMd & SRd & HD0 & CAR0).
        (* LibRepA revision 8 (zlib 1.4): the new stream's requested pair is a legal one, and its wrap is its reqwrap
           (the model equation from the call's leaf; DU/ZtKeepQ) *)
        assert (CQW0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist).
        { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAFI) as (gI & EZLI).
          cbv beta in EZLI. cbn [fst] in EZLI.
          split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.iinit2_carq _ _ _ _ _ _ _ _ _ EZLI)
                 | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.iinit2_carw _ _ _ _ _ _ _ _ _ EZLI)]. }
        assert (FI : d_arena dI = d_arena d3 /\ d_t dI = d_t d3 /\ d_prog dI = d_prog d3 /\ d_cfg dI = d_cfg d3
                     /\ d_h dI = d_h d3 /\ d_blocks dI = nb ++ d_blocks d3) by (rewrite EDI; repeat split; reflexivity).
        destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
        assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) dI c3) by (rewrite EDI; exact REL5).
        assert (WFI : vm_wf dI) by (rewrite EDI; apply vm_wf_allocW; [exact WF5x| clear - DAN AN3; lia]).
        assert (FRESH : forall b x, In b (map fst nb) -> In x (d_blocks d3) -> fst x <> b).
        { intros b x Hb Hx E. pose proof (NBI b Hb) as Nb. pose proof (di_ids _ DI3) as [FB _].
          rewrite Forall_forall in FB. pose proof (FB x Hx) as Fx. rewrite E in Fx. clear - Nb Fx. lia. }
        (* the pending invariant (A_pendCloseA.pend_closeA_fpk) *)
        assert (MOP : MemInvAo (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA (ZO_inf (zr_strm zr) ist) q
                                  (wb + WB_BIAS) nb)
                        hp AI glob_shzA F RNGI dI sI mI c3 ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendCloseA.pend_closeA_fpk
            with (d0 := d1) (d := d3) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -64).
          all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                     | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                     | exact ACI_BUFH | exact ACI_BUFH_SO | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                     | exact MO5h | exact LXo5 | idtac ].
          all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                     | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb | exact LBRI | exact FRESH
                     | exact PMd | exact SRd | reflexivity
                     | (rewrite KT32; reflexivity) | (rewrite KH32; reflexivity) | (rewrite KB32; reflexivity)
                     | (rewrite <- app_assoc in HPI; exact HPI)
                     | lazymatch goal with
                       | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                       | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                       | |- _ <= ac_sp _ => clear - FSZ; lia
                       | |- zt_slot_okA _ _ => unfold zt_slot_okA; cbn [h_p A_hsiteS.hput_eA]; split; [left; exact HD0| exact (conj CAR0 CQW0)]
                       end
                     | idtac ].
          - intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite USP, <- app_assoc; exact HC| exact NX].
          - unfold A_hputLS.srep_ofA, ab3_addr. cbn [fst snd]. apply SRINF. exact SRd. }
        assert (OBI : d_out_bytes dI = d_out_bytes d) by (rewrite EDI; exact OB3).
        (* ==== dsl_note at the pending library (opened) ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE_P (ZO_inf (zr_strm zr) ist) q (wb + WB_BIAS) nb F RNGI dI sI mI c3 ((p, A, 16 + 112) :: LA) (NL ++ LBL)
                    errv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_inf_wb
                    (wi_lineW wb (zr_rc zr))
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i wb;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_FMT (sp + -64) []);
            [ exact AOK
            | fpAk FPLEt; [ exact FP]
            | exact MOP | exact SF0 | exact SF3
            | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.NOTE_STACK_A; clear - SPLO; lia
            | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
            | clear - SP16; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil;
              clear - SPLO ALS ALO AL FSZ AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.args_staticA app]; split; [| split; [| exact I]];
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.arg_staticA];
              (split; [clear - WBR RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32W])
            | unfold wi_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_want_inf; clear - WBR RCR; lia
            | vm_compute; reflexivity
            | apply wi_line_lenW
            | apply wi_line_bytesW
            | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
            | exact FRM0I ]. }
        cbv beta. intros [[] dN] sN RNGN msN (FPLEN & PON).
        destruct PON as (n0 & n1 & n2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & n3 & n4 & n5 & n6 & FRN & fcN & mN & -> & FRM0N
                         & EdN & MON & PRN & MUN & WMN & KPN).
        cbn [snd] in EdN. subst dN.
        set (dN := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI) in *.
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_NOTE; cbn; lia).
        cbv beta iota. rewrite RCOK. change (Z_OK =? Z_OK) with true. cbv iota.
        fptr_as FPLEt FPLEN FPLEtN.
        pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & STKN & _).
        assert (KN : forall A0 cs, rw_cells psegs mI A0 cs -> sp + -64 <= A0 -> rw_cells psegs mN A0 cs).
        { intros A0 cs RC HA0. pose proof (rw_cells_bound _ _ _ _ RC) as RB.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|].
          intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq;
            [apply KPN; clear - Hx HA0 RB; lia| apply WMN]. }
        (* the D-state through the note *)
        assert (DII : dinv dI).
        { rewrite EDI. apply dinv_allocW; [exact DI3| clear - DAN AN3; lia|].
          eapply ids_ok_growW; [exact (di_ids _ DI3)| exact NBI| exact NBD| clear - DAN; lia]. }
        assert (PCI : d_pc dI <= d_fe dI) by (rewrite EDI; exact PC3).
        pose proof (wi_line_lenW wb (zr_rc zr)) as LLI.
        assert (MFI : mfA 1 d dI).
        { change (mfA (0 + 1) d dI). eapply mfA_transW; [exact MF03| | lia| lia].
          rewrite EDI. apply mfA_allocW; [exact PC3| clear - DAN; lia]. }
        assert (MFN : mfA 1 dI dN).
        { apply mfA_of_mfW. unfold dN.
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
            with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_mf; [clear - LLI; lia| exact PCI]. }
        assert (MFdN : mfA 1 d dN) by (eapply mfA_joinW; [exact MFI| exact MFN| apply vnote_alloc_nW| exact OBI]).
        assert (DIN : dinv dN).
        { unfold dN. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.vnote_dA true (wi_lineW wb (zr_rc zr)) dI)
            with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d true (wi_lineW wb (zr_rc zr)) dI).
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.vnote_d_dinv; [clear - LLI; lia| | exact DII].
          rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
        pose proof MFdN as [MFp _ _ MFfe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MFpc _ _ _ _ _].
        assert (PCN : d_pc dN <= d_fe dN) by (clear - MFpc MFfe; lia).
        (* the stack from want_inf's sp up: want_inf's frame, then the arm's *)
        set (WF8 := [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in *.
        assert (FRMN : rw_cells psegs mN sp (flo ++ C8 hv0 :: fhi)) by (apply KN; [exact FRMI| clear - FSZ; lia]).
        assert (FRWN : rw_cells psegs mN (sp + -64) WF8).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in FRWI. apply KN; [exact FRWI| clear - FSZ; lia]. }
        assert (FRAN : rw_cells psegs mN (sp + -64) (WF8 ++ flo ++ C8 hv0 :: fhi)).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [exact FRWN|].
          unfold WF8. cbn [cells_size csize Nat.add]. replace (sp + -64 + Z.of_nat 64) with sp by lia. exact FRMN. }
        (* ==== rc = Z_OK: n = wb + 64; dsl_hput(V, K_INF, q, n) (A_wantinfWA.wi_putA, A_hputLS.hput_siteLA_stmt) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_putA.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hputLS.hput_siteLA_stmt in HPUTL.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (HPUTL F RNGN _ _ _ _ _ _ _ _ _ _ _ _ (sp + -64) (WF8 ++ flo ++ C8 hv0 :: fhi));
            [ exact AOK
            | fpAk FPLEtN; [ exact FP]
            | exact MON | exact DIN
            | rewrite (mfa_prog _ _ _ MFdN); exact PLP
            | exact FRAN
            | rewrite cells_size_app; unfold WF8; cbn [cells_size csize Nat.add]; clear - FSZ; lia
            | clear - SPT; lia   (* s5: the hput site's new premise (`sp - 64 <= ac_sp F - 32`), from this site's out-slot premise *)
            | clear - SP16; Z.div_mod_to_equations; lia
            | unfold ARM_STACK_A, KILL_STACK_A; clear - SPLO; lia
            | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]
            | unfold WB_BIAS; clear - WBR; lia
            | vm_compute; reflexivity
            | exact FRM0N ]. }
        cbv beta. intros [slot dH] sH RNGH msH (FPLEH & POH).
        destruct POH as (raH & h0 & h1 & h2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & h3 & h4 & h5 & h6 & FRH & fcH & mH & dk & cH
                         & -> & FRM0H & MCH & FRMH & PRH & ESL & KFR & DIK & EdH & DIH & SLT & PWS & WRH).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_HPUT)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_HPUT; cbn; lia).
        (* ---- what every return needs: the invariant opened at mH, the frames, the preservation, the D-state ---- *)
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGH dH sH mH cH) MCH) as (LAH & LBLH & errvH & MOH).
        pose proof MOH as (VH & RELH & WFH & CHH & SCRH & HPH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H & ERRH
                           & SPCH & MIH & STKH & AUXH & RTH & SZ0H & SWH & SZVH & GSH & VHUH & PENH).
        assert (STH : stk psegs mH (ac_lo F) (sp + -64)).
        { destruct (stk_split psegs mH (ac_lo F) (sp + -64) (ac_sp F) STKH ltac:(clear - SPLO ALS FSZ; lia)) as [S _].
          exact S. }
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRMH. destruct FRMH as (FRWH & FRAH).
        unfold WF8 in FRAH. cbn [cells_size csize Nat.add] in FRAH. replace (sp + -64 + Z.of_nat 64) with sp in FRAH by lia.
        fptr_as FPLEtN FPLEH FPLEtH.
        assert (PRH0 : presFA AI F (winVA F) m mH).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRN| exact PRH]. }
        assert (WRH0 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mH (wa a) <> None).
        { intros a Ha HB W. apply (WRH a Ha); [| apply WMN; exact (WR0I a Ha HB W)].
          destruct HB as (b & Hb & Hr). exists b. split; [| exact Hr].
          apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb]. }
        assert (MFH : mfA 1 d dH).
        { rewrite EdH. change 1 with (1 + 0). eapply mfA_transW; [exact MFdN| | lia| lia].
          eapply mfA_hputW; [exact KFR| exact PCN]. }
        assert (HEH : nthN slot (d_h dH) h_empty
                      = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist); h_n := wb + WB_BIAS |}).
        { rewrite EdH. cbn [d_h sd_h]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
          pose proof (vw_h_len _ (di_wf _ DIK)) as HL. clear - HL SLT. lia. }
        assert (Q0 : 0 < q < 2^64) by (unfold q; clear - BK AH; lia).
        assert (NR : 0 <= wb + WB_BIAS < 2^64) by (unfold WB_BIAS; clear - WBR; lia).
        destruct HNS as [HN0|HNS].
        * (* ======== hn = NULL: return q (A_wantinfWA.wi_put0A) ======== *)
          subst hn.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_put0A.
          all: lazymatch goal with
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
               | |- _ => first [ reflexivity | exact STH | exact FRWH | exact MIH
                               | (rngkx FPLEtH FSTKk)
                               | idtac ]
               end.
          all: try (clear - ALS SPLO; lia).
          all: try (unfold zu64; clear - SP16; lia).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
          do 14 eexists. exists FRH, fcH, mH, cH, q, hv0.
          split; [reflexivity|]. split; [exact FRM0H|]. split; [exact MCH|]. split; [exact FRAH|].
          split; [exact PRH0|]. split; [exact DIH|]. split; [exact MFH|]. split; [exact WRH0|].
          split; [exact Q0|]. split; [exact SLT|]. split; [exact NR|].
          split; [exact HEH|]. split; [exact PWS| reflexivity].
        * (* ======== hn = the slot: *hn = n, return q (A_wantinfWA.wi_putNA) ======== *)
          set (k0 := Z.of_nat (cells_size flo)) in *.
          assert (K0R : 0 <= k0) by (unfold k0; lia).
          assert (FSZ' : sp + k0 + 8 <= ac_sp F).
          { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
          pose proof FRAH as FRS. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS.
          destruct FRS as (FLOH & FHIH). fold k0 in FHIH.
          change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHIH.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHIH. destruct FHIH as (HVH & FHRH).
          cbn [cells_size csize Nat.add] in FHRH.
          assert (HNZ : hn <> 0) by (clear - HNS K0R SPLO ALS ALO AL; lia).
          assert (SZHH : shz0 psegs mH hn 8).
          { unfold stk_shz0, ARM_STACK_A in SZ0H.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs mH (ac_sp F - 131072) 131072);
              [clear - ALS ALO AL; lia| clear - HNS K0R SPLO; lia| lia| clear - HNS FSZ'; lia| clear - AAB AB47; lia| exact SZ0H]. }
          assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH hn 8).
          { rngk_sub FPLEtH FSTK; [ clear - HNS K0R SPLO ALS; lia| ].
            clear - HNS FSZ' TOP SPT. lia. }
          assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNGH (shadow_of hn) 1).
          { rngk_sub FPLEtH FSTKS; [ |];
              unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
              clear - HNS K0R FSZ' SPLO ALS ALO AL TOP SPT; Z.div_mod_to_equations; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_putNA.
          all: lazymatch goal with
               | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
               | |- _ => first [ exact HNZ | exact SZHH | exact RHN | exact RHS | exact STH | exact FRWH | exact MIH
                               | (rewrite HNS; exact HVH)
                               | (rngkx FPLEtH FSTKk)
                               | idtac ]
               end.
          all: try (clear - HNS HN8 SP16 K0R; Z.div_mod_to_equations; lia).
          all: try (clear - HNS K0R FSZ' AAB AB47; lia).
          all: try (clear - ALS SPLO; lia).
          all: try (unfold zu64; clear - HNS K0R FSZ' AAB AB47 SPLO ALS ALO AL; lia).
          all: try (clear - ALO; lia).
          intros mS MUS WMS MIS HCS.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
          (* the arm's frame at mS, the slot holding n *)
          assert (FRMS : rw_cells psegs mS sp (flo ++ C8 (wz (wb + WB_BIAS)) :: fhi)).
          { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
            - eapply rw_cells_transport; [exact FLOH| exact MUS| exact WMS|]. cbn [disjoint_from]. fold k0.
              split; [clear - HNS; lia| exact I].
            - fold k0. change (C8 (wz (wb + WB_BIAS)) :: fhi) with ([C8 (wz (wb + WB_BIAS))] ++ fhi).
              apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [rewrite <- HNS; exact HCS|].
              cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHRH| exact MUS| exact WMS|].
              cbn [disjoint_from]. split; [clear - HNS; lia| exact I]. }
          assert (STAS : stk psegs mS (ac_lo F) (ac_sp F)).
          { pose proof (stk_release psegs mS (ac_lo F) sp _ STF FRMS ltac:(clear - SPLO ALS; lia)) as X.
            replace (sp + Z.of_nat (cells_size (flo ++ C8 (wz (wb + WB_BIAS)) :: fhi))) with (ac_sp F) in X; [exact X|].
            rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
          assert (WAS : warmA F [(hn, hn + 8)] []).
          { apply warmA_cons_stk; [clear - HNS K0R SPLO ALS; lia| clear - HNS FSZ'; lia| apply warmA_nil]. }
          assert (SIS : scr_ivsA LAH []) by (intros iv []).
          assert (SZ0S : stk_shz0 psegs mS (ac_sp F) ARM_STACK_A).
          { unfold ARM_STACK_A in *. unfold stk_shz0, shz0 in SZ0H |- *.
            eapply u8ro_shadow_keepW; [exact SZ0H| exact MUS| clear - ALS ALO AL AAB AB47; lia| | clear - HNS K0R SPLO ALS ALO AL; lia].
            rewrite repeat_length. apply nshz_smallW; clear - ALS ALO AL AAB AB47; lia. }
          exists h0, h1, h2, g1, g2, g3, g4, g5, g6, g7, h3, h4, h5, h6, FRH, fcH, mS, cH, q, (wz (wb + WB_BIAS)).
          split; [reflexivity|]. split; [exact FRM0H|].
          split.
          { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
              [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
              | exact MOH| exact AOK| exact MUS| exact WMS| exact WAS| exact SIS| exact MIS| exact STAS| | reflexivity
              | exact SZ0S| | | exact RELH| exact WFH| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
              | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
            - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SOH| exact MUS| exact WMS| |];
                cbn [disjoint_from]; repeat split; clear - HNS K0R SPLO ALS ALO AL; lia.
            - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
                [exact SCRH| reflexivity| exact MUS| exact WMS| | | | |];
                try (cbn [disjoint_from]; split; [clear - HNS K0R SPLO ALS ALO AL; lia| exact I]).
              intros b Hb.
              assert (INb : In b (ac_lb F ++ LAH ++ LBLH)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNGH mH sH LAH LBLH b HPH INb) as BB.
              cbn [disjoint_from]. split; [clear - BB HNS K0R SPLO ALS ALO AL; lia| exact I].
            - unfold VAT in *. eapply rw_cells_transport; [exact VH| exact MUS| exact WMS|]. rewrite vcells_size.
              cbn [disjoint_from]. unfold VSIZE. split; [clear - VT HNS K0R SPLO ALS ALO AL; lia| exact I]. }
          split; [exact FRMS|].
          split.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRH0|].
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
              first [ exact ACI_FILE | exact ACI_BUF | exact HPH | exact AOK | exact MUS | exact WMS | exact WAS | exact SIS ]. }
          split; [exact DIH|]. split; [exact MFH|].
          split; [intros a Ha HB W; apply WMS; exact (WRH0 a Ha HB W)|].
          split; [exact Q0|]. split; [exact SLT|]. split; [exact NR|].
          split; [exact HEH|]. split; [exact PWS|].
          replace (hn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HNZ). reflexivity.
  Qed.

  (** r2 speed (         ,      (4)): want_inf_siteA's granted-path tail from the two inlined choices on (wi_choiceA,
      inflateInit2_'s entry and call, up to the note tail want_inf_tail_noteW), split off as a Section lemma so the main
      Qed is under the gate (k44: 2.17 s u with it; k45 with this region stubbed: 1.50 s u at load ~216). Statement
      generated by                                      from a Show dump at the cut, with EVERY context name as a premise
      (the tail's choice blocks close goals by assumption); the context's local definitions (c2, d2, q) are let-binders
      (x : T := body), as at the cut (                  ); the proof is the tail's text verbatim *)
  Lemma want_inf_tail_choiceW :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (sp : Z)
      (flo : list cell)
      (fhi : list cell)
      (hv0 : word)
      (x1 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x12 : word)
      (x13 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m)
      (LR : LIB m d (pws c) LA LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (pb : aptrA)
      (Ab : Z)
      (kb : Z)
      (IB1 : Ab <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb)
      (ERR : rw_cells psegs m RERRNO_A [C4 errv])
      (SPC : astdout_ptr_cells m)
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (AUX : rauxv_okA m (ac_ab F))
      (RTC : RtCellsA.rt_cellsA m)
      (SZ0 : stk_shz0 psegs m (ac_sp F) 131072)
      (SW : stk_shw psegs m (ac_sp F) 131072)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PEN : PenvA.penvA RNG m)
      (DI : dinv d)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (HTR : In [ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 92] (ABase.al_U (ac_L F)))
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV)
      (FRM : rw_cells psegs m sp (flo ++ C8 hv0 :: fhi))
      (FSZ : sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) = ac_sp F)
      (SPT : sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (64 + 64 + 32768) <= sp)
      (HNS : hn = 0 \/ hn = sp + Z.of_nat (cells_size flo))
      (HN8 : Z.of_nat (cells_size flo) mod 8 = 0)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (FRM0 : frm0 fc)
      (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv)
      (A32 : ac_sp F mod 32 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (FR32 : ac_fr F mod 32 = 0)
      (INB : In (ac_buf F) (ac_lb F))
      (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrA.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (FIMG : ExecF.rng RNG 65536 (AddrA.img_hi - 65536))
      (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of AddrA.img_hi - shadow_of 65536))
      (FAKR : AFake_iface.afake_rng (ac_L F) RNG)
      (FV : ExecF.rng RNG (V_A F) A_V_SIZE)
      (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR : ExecF.rng RNG (ac_fr F) 2048)
      (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256)
      (FRB : 0 <= sp /\ sp + Z.of_nat (cells_size (flo ++ C8 hv0 :: fhi)) <= 2 ^ 64)
      (H64 : ac_lo F + 64 <= sp)
      (HAT : ATOP <= ac_lo F)
      (HSP : sp <= 2 ^ 64)
      (STL : stk psegs m (ac_lo F) sp)
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_INF d = (None, d1))
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c)))
      (WF1 : vm_wf d1)
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_INF = None)
      (VT : V_A F + 648 <= ATOP)
      (WFC : vmc_wf c)
      (PRE : u8_pre (V_A F) c (to_bytes (d_prog d)))
      (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d)))
      (SHB0 : shbase_ok psegs m)
      (SZV0 : shz0 psegs m (V_A F) 648)
      (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c))
      (RVA : amem_rng (V_A F) 648)
      (RPA : amem_rng (mv_prog c) (mv_prog_len c))
      (VIMA : AddrA.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (m1 : mem)
      (MU1 : munch [(sp - 64, sp)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (ST1 : stk psegs m1 (ac_lo F) (sp + -64))
      (FR1 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m1 (wz 0))
      (SHB1 : shbase_ok psegs m1)
      (DJF : forall A n : Z, A + n <= sp - 64 \/ sp <= A -> disjoint_from [(sp - 64, sp)] A n)
      (V1 : VAT psegs m1 (V_A F) c)
      (WFc : vmc_wf c)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + 648 <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + 648 <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d)))
      (LOA : 140735332483072 <= sp - 64)
      (SZV1 : shz0 psegs m1 (V_A F) 648)
      (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c))
      (SZOA : shz0 psegs m1 (sp + -64) 8)
      (NC1 : rw_cells psegs m1 (sp + -64) [C8 (wz 0)])
      (EBUF : ac_buf F = (pb, Ab, kb))
      (INHb : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := kb |} (LBa F LA LBL))
      (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c))
      (WPG : CalleeF6a.win_shad_rng RNG (mv_prog c) (mv_prog_len c))
      (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))))
      (RSS : ExecF.rng RNG (shadow_of (sp + -64)) 1)
      (y11 : word)
      (y12 : word)
      (y13 : word)
      (y14 : word)
      (y15 : word)
      (y16 : word)
      (y17 : word)
      (m2 : mem)
      (MU2 : munch [(V_A F + 16, V_A F + 24); (sp + -64, sp + -64 + 8); (sp + -64 - 16, sp + -64)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c)))
      (PB2 : u8ro psegs m2 (mv_prog c) (to_bytes (d_prog d)))
      (ST2 : stk psegs m2 (ac_lo F) (sp + -64))
      (NC2 : rw_cells psegs m2 (sp + -64) [C8 (wz 0)])
      (SHB2 : shbase_ok psegs m2)
      (SZV2 : shz0 psegs m2 (V_A F) 648)
      (SZP2 : shz psegs m2 (mv_prog c) (mv_prog_len c))
      (SZOA2 : shz0 psegs m2 (sp + -64) 8)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (DI1 : dinv d1)
      (MF1 : mfA 1 d d1)
      (MU02 : munch [(sp - 80, sp); (V_A F + 16, V_A F + 24)] m m2)
      (WM02 : wmono psegs m m2)
      (VBAND : V_A F + 648 <= 2147446784 \/ 17594333495296 <= V_A F)
      (SZ0K : forall m' : mem, munch [(sp - 80, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A)
      (LAD : forall b : ablk3, In b LA -> disjoint_from [(sp - 80, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b))
      (FR2 : forall nw : word, rw_cells psegs m2 (sp + -64) [C8 nw] -> A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 nw)
      (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi))
      (FRW2 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 (wz 0))
      (STA2 : stk psegs m2 (ac_lo F) (ac_sp F))
      (WA : warmA F [(sp - 80, sp); (V_A F + 16, V_A F + 24)] [])
      (SI : scr_ivsA LA [])
      (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv)
      (s2 : PStateA)
      (RNG2 : footprint)
      (FPLE2 : ITreeAU2.fp_le RNG RNG2)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m3 : mem)
      (ZC : A_sitesA.zsite_commonA AI glob_shzA F s s2 d1 LA LBL (sp + -64) m2 m3 errv)
      (VH3 : vhull_okA RNG2 m3 (V_A F))
      (p : aptrA)
      (A : Z)
      (BR : ABase.ablock_range A (16 + 112))
      (LIVE : d_live d1 + (16 + 112) <= 4194304)
      (c2 : vmc := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112))
      (V3 : VAT psegs m3 (V_A F) c2)
      (d2 : DS := A_zallocA.zgrantA d1 p (16 + 112))
      (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF3 : vm_wf d2)
      (CH3 : arena_chain psegs m3 A (d_arena d2) ((p, A, 16 + 112) :: LA))
      (SCR3 : scratch_okA m3 d2 ((p, A, 16 + 112) :: LA))
      (HP3 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3)
      (LR3 : LIB m3 d1 (pws (set_pc c (u8_pc c))) LA LBL)
      (q : Z := A + 16)
      (BLK3 : rw_cells psegs m3 q [CB 112 (repeat (Z_to_bv 8 0) 112)])
      (RA3 : ExecF.rng RNG2 A (16 + 112))
      (RSA3 : ExecF.rng RNG2 (AsanEmbed.shad A) (AsanEmbed.shlen (16 + 112 + 7)))
      (MI3 : mem_inv psegs m3)
      (STA3 : stk psegs m3 (ac_lo F) (ac_sp F))
      (ERR3 : rw_cells psegs m3 RERRNO_A [C4 errv])
      (AUX3 : rauxv_okA m3 (ac_ab F))
      (SOE3 : psa_so s2 = psa_so s)
      (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1)
      (SO3 : stdout_file m3 (psa_so s2))
      (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d1)))
      (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d1)))
      (UP3 : astdout_ptr_cells m3)
      (RT3 : RtCellsA.rt_cellsA m3)
      (SZ3 : stk_shz0 psegs m3 (ac_sp F) ARM_STACK_A)
      (SW3 : stk_shw psegs m3 (ac_sp F) ARM_STACK_A)
      (SZV3 : shz0 psegs m3 (V_A F) A_V_SIZE)
      (GS3 : glob_shzA m3)
      (FRK3 : forall (A0 : Z) (cs : list cell), rw_cells psegs m2 A0 cs -> sp + -64 <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m3 A0 cs)
      (PR23 : presFA AI F (winVA F) m2 m3)
      (ZP3 : A_zallocA.zpresA AI (LBa F LA LBL) (sp + -64) (V_A F) m2 m3)
      (HP2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m2)
      (PEN2m : PenvA.penvA_m m2)
      (PEN2r : PenvA.penvA_rng RNG)
      (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi))
      (FRW3 : A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m3 (wz 0))
      (ST3 : stk psegs m3 (ac_lo F) (sp + -64))
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None)
      (B1 : (u8DA d2).1 = u8_val c2 (to_bytes (d_prog d2)))
      (R4 : vm_rel hp (ac_pay F) (ac_cfg F) (u8DA d2).2 (set_pc c2 (u8_pc c2)))
      (W4 : vm_wf (u8DA d2).2)
      (K4 : A_hsiteA.dkeepA d2 (u8DA d2).2)
      (B2 : (u8DA (u8DA d2).2).1 = u8_val (set_pc c2 (u8_pc c2)) (to_bytes (d_prog (u8DA d2).2)))
      (R5 : vm_rel hp (ac_pay F) (ac_cfg F) (u8DA (u8DA d2).2).2 (set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2)))))
      (W5 : vm_wf (u8DA (u8DA d2).2).2)
      (K5 : A_hsiteA.dkeepA (u8DA d2).2 (u8DA (u8DA d2).2).2)
      (BK : AddrA.img_hi <= A /\ A + (16 + 112) <= 2147446784 \/ 17594333495296 <= A /\ A + (16 + 112) <= ATOP)
      (BN0 : 0 <= 16 + 112)
      (BTOP : A + (16 + 112) <= ATOP)
      (B16 : A mod 16 = 0)
      (INQ : In {| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 16 + 112 |} (LBa F ((p, A, 16 + 112) :: LA) LBL))
      (SHQ : shz psegs m3 q 112)
      (RQ : ExecF.rng RNG2 q 112)
      (SZQ : shz0 psegs m3 q 112)
      (RQS : ExecF.rng RNG2 (shadow_of q) 14)
      (BLK3' : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8); CB 24 (repeat (Z_to_bv 8 0) 24)])
      (FAR3 : rw_cells psegs m3 AddrA.d_fa_ready [C1 (Z_to_bv 8 1)])
      (QPOS : 0 < q)
      (QAL8 : q mod 8 = 0)
      (QBAND0 : AddrA.img_hi <= q /\ q + 112 <= 2147446784 \/ 17594333495296 <= q /\ q + 112 <= ATOP)
      (m4 : mem)
      (z10 : word)
      (z11 : word)
      (z12 : word)
      (MU4 : munch [(q + 64, q + 88)] m3 m4)
      (WM4 : wmono psegs m3 m4)
      (MI4 : mem_inv psegs m4)
      (BLK4 : rw_cells psegs m4 q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)])
      (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL)
      (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv)
      (PLP2 : 0 < zlength (d_prog d2))
      (WFC3 : vmc_wf c2)
      (PRE3 : u8_pre (V_A F) c2 (to_bytes (d_prog d2)))
      (PB3 : u8ro psegs m3 (mv_prog c2) (to_bytes (d_prog d2)))
      (SHB3 : shbase_ok psegs m3)
      (SZV3' : shz0 psegs m3 (V_A F) 648)
      (SZP3 : shz psegs m3 (mv_prog c2) (mv_prog_len c2))
      (RVA3 : amem_rng (V_A F) 648)
      (RPA3 : amem_rng (mv_prog c2) (mv_prog_len c2))
      (VIMA3 : AddrA.img_hi <= V_A F)
      (PLP3 : 0 < mv_prog_len c2)
      (BUFAP : Ab + kb <= A \/ A + (16 + 112) <= Ab)
      (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F)
      (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64)
      (V4 : VAT psegs m4 (V_A F) c2)
      (PB4 : u8ro psegs m4 (mv_prog c2) (to_bytes (d_prog d2)))
      (SZV4 : shz0 psegs m4 (V_A F) 648)
      (PR3 : 0 <= mv_prog c2 /\ mv_prog c2 + mv_prog_len c2 <= 2 ^ 47)
      (SZP4 : shz psegs m4 (mv_prog c2) (mv_prog_len c2)),
    ExecF.evtF psegs RNG2 (fun ms' : machine_state => implMDA RNG2 ((' (os, zr) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => Inflate.inflateInit2_m ivar_16 hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 (true, d2).2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 (true, d2).2).2).1));; znote psa_so set_so_psa (DslBytes.s "want_inf wb=" ++ sdecZ (ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 (true, d2).2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 (true, d2).2).2).1) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some st => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_INF (Some (ZO_inf (zr_strm zr) st)) (ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 (true, d2).2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 (true, d2).2).2).1 + WB_BIAS);; ret (Some (slot, ZArmsGen.iwb_of (8 + Z.of_N (A_hsiteA.choiceDA 8 (true, d2).2).1) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 (true, d2).2).2).1 + WB_BIAS, zr_strm zr, st)) else ret None | None => ret None end) (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 8 (true, d2).2).2).2) s2 (fun (r : option ZArmsGen.infh * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG' /\ A_wisiteS.wiA_postA LIB hp AI glob_shzA F d m LA sp hn flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms'0) ms') (MS (mkR (wz A_wantinfWA.A_WI_RET_ZALLOC) (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) (wz q) z10 z11 z12 a3 a4 a5 a6 a7 (wz (V_A F)) x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (wz A_wantinfWA.A_WI_CHOICE) fc None m4 (seg_rom psegs)).
  Proof.
 intros F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR PLP ROOM RSV FRM FSZ SPT SP16 SPLO HNS HN8 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS FRB H64 HAT HSP STL FSTKk d1 EG REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT WFC PRE PB SHB0 SZV0 SZP0 RVA RPA VIMA PLP' m1 MU1 WM1 MI1 ST1 FR1 SHB1 DJF V1 WFc ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MU2 WM2 MI2 V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2 FRM2 FRW2 STA2 WA SI MO2 s2 RNG2 FPLE2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 p A BR LIVE c2 V3 d2 REL3 WF3 CH3 SCR3 HP3 LR3 q BLK3 RA3 RSA3 MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3 SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRM3 FRW3 ST3 PR03 WR03 B1 R4 W4 K4 B2 R5 W5 K5 BK BN0 BTOP B16 INQ SHQ RQ SZQ RQS BLK3' FAR3 QPOS QAL8 QBAND0 m4 z10 z11 z12 MU4 WM4 MI4 BLK4 LR3g MO3 PLP2 WFC3 PRE3 PB3 SHB3 SZV3' SZP3 RVA3 RPA3 VIMA3 PLP3 BUFAP VQ QBAND V4 PB4 SZV4 PR3 SZP4.
 pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_choiceA with (v := c2) (q := q).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, _ => idtac
             | |- _ => first [ exact V4 | exact PB4 | exact MI4 | exact PRE3 | exact PLP3 | exact SZV4 | exact SZP4
                             | exact RVA | exact RPA3 | exact VIMA
                             | (rngk FPLE2; [ assumption])
                             | assumption | (unfold zu64; lia) | lia | idtac ]
             end.
        intros m5 z14 z15 MU5 WM5 MI5 V5.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        (* the model's window bits = the machine's (B1 / B2, N vs Z mod) *)
        assert (EWB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.iwb_of
                        (8 + Z.of_N (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 d2)))
                        (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                                (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 d2))))
                      = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2))).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wiA_wb.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [fst snd] in B1, R4, W4, K4 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [fst snd] in B2 |- *.
          rewrite EU2 in B2. cbn [fst] in B2.
          assert (PD : d_prog d2' = d_prog d2) by (destruct K4 as (KK & _); exact KK).
          rewrite PD in B2. rewrite <- B1, <- B2.
          pose proof (u8_val_range c2 (to_bytes (d_prog d2))) as BR1. rewrite <- B1 in BR1.
          pose proof (u8_val_range (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2))) as BR2. rewrite <- B2 in BR2.
          change (8 =? 0)%N with false. change (5 =? 0)%N with false. cbn iota.
          rewrite N2Z.inj_mod. rewrite Z2N.id by lia. change 5%N with (Z.to_N 5).
          rewrite <- Z2N.inj_mod by lia. reflexivity. }
        (* the D-state at inflateInit2_'s call: d2 after the two reads *)
        set (d3 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                          (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 d2)))) in *.
        assert (KD3 : d_blocks d3 = d_blocks d /\ d_alloc_n d3 = d_alloc_n d /\ d_sched32 d3 = d_sched32 d
                      /\ d_cfg d3 = d_cfg d /\ d_prog d3 = d_prog d /\ d_h d3 = d_h d /\ d_t d3 = d_t d
                      /\ d_arena d3 = (p, 16 + 112) :: d_arena d).
        { unfold d3, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [snd] in K4, K5 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [snd] in K5 |- *.
          destruct K4 as (P4 & C4 & _ & H4 & T4 & Ar4 & Bl4 & S4 & N4 & _).
          destruct K5 as (P5 & C5 & _ & H5 & T5 & Ar5 & Bl5 & S5 & N5 & _).
          rewrite P5, C5, H5, T5, Ar5, Bl5, S5, N5, P4, C4, H4, T4, Ar4, Bl4, S4, N4.
          unfold d2. cbn. rewrite KBl, KAn, KSc, KCf, KPg, KH, KT, KAr. repeat split; reflexivity. }
        destruct KD3 as (KB3 & KN3 & KS3 & KC3 & KP3 & KH3 & KT3 & KA3).
        (* d3 against d2: the two reads move only the program counter *)
        assert (KD32 : d_blocks d3 = d_blocks d2 /\ d_alloc_n d3 = d_alloc_n d2 /\ d_sched32 d3 = d_sched32 d2
                       /\ d_cfg d3 = d_cfg d2 /\ d_prog d3 = d_prog d2 /\ d_h d3 = d_h d2 /\ d_t d3 = d_t d2
                       /\ d_arena d3 = d_arena d2).
        { unfold d3, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA.
          destruct (u8DA d2) as [b1 d2'] eqn:EU1. cbn [snd] in K4, K5 |- *.
          destruct (u8DA d2') as [b2 d2''] eqn:EU2. cbn [snd] in K5 |- *.
          destruct K4 as (P4 & C4 & _ & H4 & T4 & Ar4 & Bl4 & S4 & N4 & _).
          destruct K5 as (P5 & C5 & _ & H5 & T5 & Ar5 & Bl5 & S5 & N5 & _).
          rewrite P5, C5, H5, T5, Ar5, Bl5, S5, N5, P4, C4, H4, T4, Ar4, Bl4, S4, N4. repeat split; reflexivity. }
        destruct KD32 as (KB32 & KN32 & KS32 & KC32 & KP32 & KH32 & KT32 & KA32).
        set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wiA_v2 c2) in *.
        assert (ED3 : d3 = snd (u8DA (snd (u8DA d2)))) by (unfold d3; rewrite !choiceDA_sndW; reflexivity).
        assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3) by (rewrite ED3; exact R5).
        assert (WF5x : vm_wf d3) by (rewrite ED3; exact W5).
        (* ==== the invariant at inflateInit2_'s call ==== *)
        assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt LIB hp AI glob_shzA).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk.
          all: first [ exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                     | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_BUFH_SO | exact ACI_RSEG ]. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
        (* the blocks before the grant: apart from the new block and from V's frame, inside the heap's bounds *)
        assert (OB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b)
                  /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
        { intros b Hb.
          pose proof (blk_apart_in2W _ _ _ _ (ac_lb F) (LA ++ LBL) (ac_fk F) b (p, A, 16 + 112) HP3 Hb) as D1.
          destruct VFK as (cf & INF & VSZ).
          assert (INb : In (to_ablock b) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
          { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
              [left; exact Hb| right; right; exact Hb]. }
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb) as (B0 & _ & BB).
          destruct b as [[pb0 Ab0] kb0].
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INF'
                      ltac:(discriminate)) as [DJ|DJ];
            cbn in DJ, B0, BB; unfold ab3_addr, ab3_size in D1 |- *; cbn [fst snd] in D1 |- *;
            unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0 |- *;
            clear - D1 DJ B0 BB VSZ; repeat split; lia. }
        (* the hooks' and the choices' stores, m3 -> m5 *)
        assert (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
            unfold sub_fp; cbn [outside]; intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
        assert (OUT35 : forall a, 0 <= a < 2^64 ->
                  (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                   \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
                  outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24)] a).
        { assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
          { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
          intros a Ha HA.
          destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
          - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 Hr. repeat split; lia.
          - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 Hr. repeat split; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. unfold q. clear - Hd BK VIM. repeat split; lia.
          - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
            { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
                [pose proof (OB b (OBL b (or_introl Hb))) as (_ & _ & O3 & O4)
                | pose proof (OB b (OBL b (or_intror Hb))) as (_ & _ & O3 & O4)]; clear - O3 O4 Hr; lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
            cbn [outside]. unfold SHB in SB, QBAND. clear - SB QBAND VBAND. repeat split; lia. }
        (* the library before the grant, at its header map, carried to m5 *)
        pose proof LR3 as (HAo & LXo3).
        pose proof LXo3 as (_ & _ & LBRo & _ & _ & HL4 & _).
        assert (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
          by (eapply libx_munchW; [exact LXo3| exact MU35| exact WM35| exact OUT35]).
        (* the library at the grown list at m4 *)
        assert (LR4 : LIB m4 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { exists HAo. pose proof REPL as (_ & _ & _ & _ & _ & _ & TRA & _).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m4 d1 d2);
            [| reflexivity| reflexivity| reflexivity].
          eapply libx_munchW; [exact LXo3| exact MU4| exact WM4|].
          intros a Ha HA. pose proof (OUT35 a Ha HA) as (O1 & _ & _). split; [exact O1| exact I]. }
        assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m4).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
          constructor; [| constructor]. cbn [fst snd]. right; left.
          exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
          split; [exact INQ| cbn; unfold q; lia]. }
        (* m4: the hooks' stores lie in the new stream's payload (A_pendGA.minvc_close_callA_fpk) *)
        assert (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m4 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { eapply (MCC LIB F RNG2 RNG2 d2 d2 s2 s2 m3 m4 c2 ((p, A, 16 + 112) :: LA) LBL [] errv (sp + -64)
                    (fun a => q + 64 <= a < q + 88)).
          - exact AOK.
          - exact MO3.
          - clear - SPLO ALS. lia.
          - clear - FSZ. lia.
          - fprf.
          - intros a Ha _ NX. split; [apply MU4; rewrite wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]| apply WM4].
          - intros a Xa. left. exists (p, A, 16 + 112). split.
            + unfold lib_arenaA. cbn [length]. replace (S (length LA) - 3)%nat with (S (length LA - 3)) by (clear - HL4; lia).
              cbn [firstn]. left. reflexivity.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. unfold q in Xa. clear - Xa. lia.
          - exact HP4.
          - reflexivity.
          - eapply aef_cells_munchW; [exact AEF3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst]. unfold q.
            clear - BK. lia.
          - exact MI4.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP3| exact HP4| exact RT3].
          - eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4|]. cbn [disjoint_from]. unfold q.
            split; [clear - BK ALO AL; lia| exact I].
          - exact REL3.
          - exact WF3.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact LR4. }
        (* m5: the choices' store is V's pc word (minvo_closeW) *)
        assert (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d3 s2 m5 c3 ((p, A, 16 + 112) :: LA) LBL errv).
        { pose proof MO4 as (_ & _ & _ & _ & SCR4 & _ & _ & _ & SO4 & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ04 & _).
          eapply (minvo_closeW F RNG2 d2 d3 s2 m4 m5 [(V_A F + 16, V_A F + 24)] [] c2 c3);
            [exact MO4| exact AOK| exact MU5| exact WM5| | intros iv []| exact MI5| | | | | exact V5| exact REL5| exact WF5x
            | reflexivity| reflexivity| exact KA32| exact KH32| exact KT32| exact KB32| exact KP32| exact KC32| exact KS32
            | exact KN32].
          - constructor; [| apply warmA_nil]. right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
          - eapply stk_transport_disjoint; [exact STK4| exact MU5| exact WM5|]. cbn [disjoint_from].
            split; [clear - VT ALO; lia| exact I].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO4| exact MU5| exact WM5| |];
              cbn [disjoint_from]; repeat split; clear - VIM; lia.
          - unfold stk_shz0, shz0 in SZ04 |- *. unfold ARM_STACK_A in SZ04 |- *.
            eapply u8ro_shadow_keepW2; [exact SZ04| exact MU5| clear - ALS ALO AL; lia| | unfold SHB; clear - VBAND; lia].
            rewrite repeat_length. apply shadow_end_bandW; clear - ALS ALO AL AAB AB47; lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR4| exact KT32| exact MU5| exact WM5| | | | | ];
              try (cbn [disjoint_from]; split; [clear - VIM; lia| exact I]).
            intros b [<-|Hb]; cbn [disjoint_from]; split; try exact I.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - VQ. lia.
            + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & O2 & _). clear - O2. lia. }
        (* the same invariant at the library's header map before the grant (A_pendCloseA's input) *)
        pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
        assert (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d3 (pws c3) ((p, A, 16 + 112) :: LA) LBL HAo).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m5 d1 d3);
            [exact LXo5| rewrite KH32; reflexivity| rewrite KT32; reflexivity| rewrite KB32; reflexivity]. }
        assert (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d3 s2 m5 c3
                         ((p, A, 16 + 112) :: LA) LBL errv) by (eapply minvo_swapW; [exact MO5| exact LX5]).
        pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _ & AEF5 & SO5 & _ & _ & _ & _ & _ & _ & _ & _ & STK5 & _ & RTC5 & SZ05
                           & _ & _ & GLOB5 & _).
        pose proof (VERS m5 MI5 GLOB5) as (VB5 & VS5).
        (* the window bits *)
        assert (CHO8 : (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 d2) < 8)%N)
          by (apply choiceDA_ltW; lia).
        assert (CHO5 : (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                               (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 d2))) < 5)%N)
          by (apply choiceDA_ltW; lia).
        set (wb := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wiA_wb c2 (to_bytes (d_prog d2))) in *.
        assert (WBOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2Stmt.ir2_ok wb)
          by (rewrite <- EWB; apply iwb_okW; clear - CHO8 CHO5; lia).
        assert (WBR : -15 <= wb <= 47) by (rewrite <- EWB; apply iwb_rangeW; clear - CHO8 CHO5; lia).
        (* the stream's facts at m5 *)
        assert (NQ : nshz q 112 = 14%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold q; clear - BK; lia). change (2 ^ 3) with 8.
          replace ((q + 112 - 1) / 8 - q / 8 + 1) with 14 by (unfold q; clear - B16; Z.div_mod_to_equations; lia).
          reflexivity. }
        assert (SZQ5 : shz0 psegs m5 q 112).
        { unfold shz0 in SZQ |- *.
          assert (SE : shadow_of q + Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz q 112))) <= SHB + 2 ^ 44).
          { rewrite repeat_length. apply shadow_end_bandW; unfold q; clear - BK AL AH; lia. }
          eapply u8ro_shadow_keepW2; [| exact MU5| unfold q; clear - BK; lia| exact SE| unfold SHB; clear - VBAND; lia].
          eapply u8ro_shadow_keepW2; [exact SZQ| exact MU4| unfold q; clear - BK; lia| exact SE| exact QBAND]. }
        assert (USP : bv_unsigned (wz (sp + -64)) = sp + -64)
          by (apply unsigned_lit; clear - SPLO ALS ALO AL FSZ AAB AB47; lia).
        (* ==== inflateInit2_(q, wb, "1.3.1", 112) (A_i2wStmt.inflateInit2_stmtA) ==== *)
        cbv zeta. rewrite EWB.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        change (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5
                      (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8 (snd (true, d2)))))) with d3.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
        { (* LibRepA revision 8 (zlib 1.4): the call's LEAF is kept (A_zleafA), for the new stream's CARq / CARw *)
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
          eapply (I2W (ac_L F) RNG2 d3 s2 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL (ac_fk F) HAo m5)
            with (lo := ac_lo F) (pv := q) (wb := wb).
          - rewrite <- app_assoc. exact HP5.
          - exact RSV.
          - exact HOOK_CI.
          - rewrite KB32. exact LBRo.
          - exact AEF5.
          - exact (vw_sched32 _ WF5x).
          - pose proof (vw_alloc_n _ WF5x) as AN. clear - AN. lia.
          - rewrite KN3. destruct ROOM as (_ & RM & _). unfold ARM_TICKS_MAX in RM. clear - RM. lia.
          - exact (vw_cfg _ WF5x).
          - rewrite KB3, KN3. exact (di_ids _ DI).
          - exact MI5.
          - exact RTC5.
          - rewrite USP. destruct (stk_split psegs m5 (ac_lo F) (sp + -64) (ac_sp F) STK5 ltac:(clear - SPLO ALS FSZ; lia))
              as [S _]. exact S.
          - exact ALO.
          - unfold HIGHMEM_LO. clear - ALO AL. lia.
          - rewrite USP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.I2W_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
            clear - SPLO ALS. lia.
          - rewrite USP. clear - FSZ TOP. lia.
          - rewrite USP. clear - SP16. Z.div_mod_to_equations. lia.
          - rewrite USP. unfold stk_shz0 in SZ05 |- *. unfold ARM_STACK_A in SZ05.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.I2W_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072);
              [clear - ALS ALO AL; lia| clear - SPLO; lia| lia| clear - FSZ; lia| clear - AAB AB47; lia| exact SZ05].
          - reflexivity.
          - vm_compute. reflexivity.
          - exact FRM0.
          - exact HTR.
          - exact UZ1.
          - intros NI. exfalso. exact (NI WBOK).
          - exact VB5.
          - exact VS5.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.fresh_zstreamA.
            eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize Nat.add].
            split; [unfold q; clear - VQ; lia| exact I].
          - unfold q. clear - B16. Z.div_mod_to_equations. lia.
          - unfold q. clear - BK. lia.
          - exact SZQ5.
          - unfold amem_rng, SHB, HIGHMEM_LO, q, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A.
            clear - BK AH. lia.
          - unfold q. clear - BK. lia.
          - left. unfold q, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A. clear - BK ALO AL. lia.
          - exists (p, A, 16 + 112). split.
            + apply in_or_app. left. apply in_or_app. right. left. reflexivity.
            + unfold ab3_addr, ab3_size, q, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A. cbn [fst snd]. lia.
          - rngkx FPLE2 FSTK.
          - rngkx FPLE2 FSTKS.
          - rngkx FPLE2 FIMG.
          - rngkx FPLE2 FIMGS.
          - exact RQ.
          - change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A with 112. rewrite NQ. exact RQS.
          - clear - WBR. lia. }
        (* ==== after inflateInit2_ ==== *)
        cbv beta. intros [[os zr] dI] sI RNGI msI [POST LEAFI]. cbv beta iota in POST.
        destruct POST as (FPLEI & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRI & fcI & mI & nb & NL
                          & -> & FRM0I & EDI & DAN & NBI & NBD & LBRI & HPI & SOI & AEFI & MII & RTI & STI & SZI & KEEPI & RCR
                          & RES).
        rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_I2)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_I2; cbn; lia).
        cbv beta iota delta [fst snd].
        fptr_as FPLE2 FPLEI FPLEt.
        rewrite USP in STI, SZI.
        (* what the call keeps for want_inf: the stack at and above its sp *)
        assert (KST : forall a, sp + -64 <= a < 2^47 ->
                  mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None)).
        { intros a Ha. apply KEEPI; [clear - Ha SPLO ALS ALO AL; lia| left; rewrite USP; exact Ha|].
          intros [X|X].
          - unfold fp_strmA, q in X. clear - X Ha BK ALO AL SPLO ALS. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
            clear - X Ha SPLO ALS ALO AL. lia. }
        assert (FRMI : rw_cells psegs mI sp (flo ++ C8 hv0 :: fhi)).
        { assert (F5 : rw_cells psegs m5 sp (flo ++ C8 hv0 :: fhi)).
          { eapply rw_cells_transport; [exact FRM3| exact MU35| exact WM35|]. cbn [disjoint_from].
            unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
          destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
        assert (FRWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp mI (wz 0)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in *.
          assert (F5 : rw_cells psegs m5 (sp + -64) [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
          { eapply rw_cells_transport; [exact FRW3| exact MU35| exact WM35|]. cbn [disjoint_from cells_size csize Nat.add].
            unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
          cbn [cells_size csize Nat.add] in Hx.
          destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
        exact (want_inf_tail_noteW F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM FSZ SPT SP16 SPLO HNS HN8 RA2 A32 ALO ALS AAB AB47 FR32 TOP VFK VIM VAB FSTK FSTKS FRB FSTKk d1 EG WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE DI1 VBAND s2 RNG2 m3 p A LIVE WF3 HP3 SOE3 PR03 WR03 B1 W4 B2 BK BN0 BTOP B16 INQ QPOS QAL8 QBAND0 PLP2 VIMA3 PLP3 VQ QBAND PR3 m5 EWB KB3 KN3 KS3 KC3 KP3 KH3 KT3 KA3 KB32 KN32 KS32 KC32 KP32 KH32 KT32 KA32 ED3 REL5 WF5x OB MU35 WM35 OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h HP5 VS5 CHO8 CHO5 WBR NQ USP os zr dI sI RNGI FPLEI u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES LEAFI FPLEt KST FRMI FRWI).
  Qed.

  Theorem want_inf_siteA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.want_inf_siteA_stmt.
    intros F RNG d s m c LA LBL errv hn sp flo fhi hv0
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR PLP ROOM RSV FRM FSZ SPT SP16 SPLO HNS HN8 RA2 FRM0.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.WI_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    (* r2 speed (         ,     ): three bounds that wi_hitNA's and wi_hooksA's side goals ask for, each from the facts
       it uses, so those choice blocks close them by assumption, not by lia over the walk's context (k42 goal lists) *)
    assert (H64 : ac_lo F + 64 <= sp) by (first [ (clear - SPLO ALS; lia) | lia ]).
    assert (HAT : ATOP <= ac_lo F) by (first [ (clear - ALO; lia) | lia ]).
    assert (HSP : sp <= 2 ^ 64) by (first [ (clear - FRB; lia) | lia ]).
    (* the stack below the arm's frame, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.want_infA, ZArmsGen.want_inf.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_hget Lz K_INF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_INF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_INF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA K_INF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* ==== want_inf's prologue (A_wantinfWA.wi_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 FR1 SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_inf's frame *)
    assert (DJF : forall A n, A + n <= sp - 64 \/ sp <= A -> disjoint_from [(sp - 64, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 0x7fff7f800000 <= sp - 64) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply nshz_smallW; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply u8ro_shadow_keepW; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_smallW (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -64) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply u8ro_shadow_keepW; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply nshz_smallW; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -64) [C8 (wz 0)]).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in FR1.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. exact (proj1 FR1). }
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    (* r2 speed (         ,      (4)): closed side goals with large-context lia are abstracted, so their kernel check
       leaves want_inf_siteA's Qed *)
    { abstract (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPG;
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia). }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -64)) 1).
    { abstract (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia). }
    (* ==== dsl_hget(V, K_INF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_specA RNG (sp + -64) (V_A F) (sp + -64) (wz 0) c
                (to_bytes (d_prog d)) K_INF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      (* r2 speed (         ,     ; k42 goal list): the two rng goals first (rng_sub fails at once on the others), so
         they no longer wait on four failing lia calls each over this context *)
      all: first [ (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | (unfold K_INF; lia) | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia) | lia
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_HGET; cbn; lia).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply mfA_u8A; exact PCFE).
    (* memory so far: want_inf's frame and the slot below it, V's pc word *)
    assert (MU02 : munch [(sp - 80, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 80, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { abstract (intros m' MU'; unfold ARM_STACK_A; unfold stk_shz0, shz0 in *; eapply u8ro_transport; [exact SZ0| exact MU'|];
      rewrite repeat_length; cbn [disjoint_from]; unfold shadow_of, SHB, nshz; rewrite !Z.shiftr_div_pow2 by lia;
      change (2 ^ 3) with 8; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia);
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia). }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 80, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_inf's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -64) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m2 nw).
    { intros nw NW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in *.
      change [C8 (wz 0); C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 (wz 0)] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) in FR1.
      change [C8 nw; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
        with ([C8 nw] ++ [C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [exact NW|].
      eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
      cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_INF stream in [slot] ======== *)
      destruct HG as (Ee & SLT & HK & pv & HRES & HPP & PVR & PW).
      rewrite HRES in NC2. cbn [H_hget.hget_p H_hget.hget_n] in NC2 |- *. rewrite HRES. cbn [H_hget.hget_p].
      (* the slot holds a K_INF stream (the library's kinds law) *)
      pose proof (vw_h_len _ WF) as HL16.
      assert (INE : In e (d_h d)).
      { rewrite Ee. rewrite nthN_nth. apply nth_In. lia. }
      destruct (ll_kindsA _ _ LAWS m d (pws c) LA LBL e LR INE) as (_ & (KI & _) & _).
      destruct (KI HK) as (z & st & EP).
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & HNR). cbn beta in HNR.
      assert (PV0 : 0 < pv) by (rewrite EP in HPP; exact (ll_hp_nzA _ _ LAWS _ _ HPP)).
      destruct HNS as [HN0|HNS].
      + (* hn = NULL: return pv (A_wantinfWA.wi_hit0A) *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_hit0A RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2 | idtac ]
             end.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
        (* the arm's frame and stack at m2 *)
        assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
        { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
          repeat split; lia. }
        assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
        { pose proof (stk_release psegs m2 (ac_lo F) sp _ STF FRM2 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
        assert (WA : warmA F [(sp - 80, sp); (V_A F + 16, V_A F + 24)] []).
        { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
          right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
        assert (SI : scr_ivsA LA []) by (intros iv []).
        destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)), pv, hv0.
        split; [reflexivity|]. split; [exact FRM0|].
        split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
            [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
            | exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| | reflexivity| | | exact V2
            | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl| exact KPg| exact KCf
            | exact KSc| exact KAn].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
          - exact (SZ0K m2 MU02).
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
        split; [exact FRM2|].
        split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
                first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA
                      | exact SI ]|].
        split; [exact DI1|]. split; [exact MF1|].
        split; [intros a _ _ W; apply WM02; exact W|].
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k0 p0 n0] eqn:EN.
          cbn in HK, EP |- *. subst k0 p0. reflexivity. }
        split; [| rewrite HN0; reflexivity].
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
      + (* hn = the slot in the arm's frame: *hn = n, return pv (A_wantinfWA.wi_hitNA) *)
        set (k0 := Z.of_nat (cells_size flo)) in *.
        assert (K0R : 0 <= k0) by (unfold k0; lia).
        assert (FSZ' : sp + k0 + 8 <= ac_sp F).
        { rewrite <- FSZ. unfold k0. rewrite cells_size_app. cbn [cells_size csize]. lia. }
        assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
        { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
          repeat split; lia. }
        pose proof FRM2 as FRS. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FRS.
        destruct FRS as (FLO2 & FHI2). fold k0 in FHI2.
        change (C8 hv0 :: fhi) with ([C8 hv0] ++ fhi) in FHI2.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app in FHI2. destruct FHI2 as (HV2 & FHR2).
        cbn [cells_size csize Nat.add] in FHR2.
        assert (HNZ : hn <> 0) by lia.
        assert (SZH2 : shz0 psegs m2 hn 8).
        { pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in S2.
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
          exact S2. }
        assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG hn 8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
        assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of hn) 1).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
            unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_hitNA RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
             (* r2 speed (         ,     ; k42 goal list): the exact choices before the lia ones, so the rw_cells /
                stk / wi_frameA goals no longer wait on two failing lia calls each over this context *)
             | |- _ => first [ assumption | exact ST2 | exact (FR2 _ NC2) | exact MI2 | (rewrite HNS; exact HV2)
                             | (unfold zu64; lia) | lia | idtac ]
             end.
        intros m3 MU3 WM3 MI3 HC3.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
        (* memory: the frames, V's pc word, the slot *)
        assert (MU03 : munch [(sp - 80, sp); (V_A F + 16, V_A F + 24); (hn, hn + 8)] m m3).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]];
            unfold sub_fp; cbn [outside]; intros; lia. }
        assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM02| exact WM3]).
        (* the arm's frame at m3, the slot holding n *)
        assert (FRM3 : rw_cells psegs m3 sp (flo ++ C8 (wz (h_n e)) :: fhi)).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split.
          - eapply rw_cells_transport; [exact FLO2| exact MU3| exact WM3|]. cbn [disjoint_from]. fold k0. split; [lia| exact I].
          - fold k0. change (C8 (wz (h_n e)) :: fhi) with ([C8 (wz (h_n e))] ++ fhi).
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABytes.rw_cells_app. split; [rewrite <- HNS; exact HC3|].
            cbn [cells_size csize Nat.add]. eapply rw_cells_transport; [exact FHR2| exact MU3| exact WM3|].
            cbn [disjoint_from]. split; [lia| exact I]. }
        assert (STA3 : stk psegs m3 (ac_lo F) (ac_sp F)).
        { pose proof (stk_release psegs m3 (ac_lo F) sp _ STF FRM3 ltac:(lia)) as X.
          replace (sp + Z.of_nat (cells_size (flo ++ C8 (wz (h_n e)) :: fhi))) with (ac_sp F) in X; [exact X|].
          rewrite <- FSZ. rewrite !cells_size_app. reflexivity. }
        assert (WA : warmA F [(sp - 80, sp); (V_A F + 16, V_A F + 24); (hn, hn + 8)] []).
        { apply warmA_cons_stk; [lia| lia|]. constructor.
          - right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
          - apply warmA_cons_stk; [lia| lia| apply warmA_nil]. }
        assert (SI : scr_ivsA LA []) by (intros iv []).
        assert (SZ03 : stk_shz0 psegs m3 (ac_sp F) ARM_STACK_A).
        { pose proof (SZ0K m2 MU02) as S2. unfold ARM_STACK_A in *. unfold stk_shz0, shz0 in *.
          eapply u8ro_shadow_keepW; [exact S2| exact MU3| lia| | lia].
          rewrite repeat_length. apply nshz_smallW; lia. }
        destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), pv,
          (wz (h_n e)).
        split; [reflexivity|]. split; [exact FRM0|].
        split.
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
            [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
            | exact MO0| exact AOK| exact MU03| exact WM03| exact WA| exact SI| exact MI3| exact STA3| | reflexivity
            | exact SZ03| | | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl
            | exact KPg| exact KCf| exact KSc| exact KAn].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU03| exact WM03| |];
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR| exact KT| exact MU03| exact WM03| | | | |];
              cbn [disjoint_from]; unfold VSIZE in *; try (repeat split; lia).
            intros b Hb. pose proof (LAD b Hb) as (D1 & D2 & _).
            assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
            (* r2 speed (         ,     ; k40 profile: `repeat split; lia` here was 1.5 s u, 94% in xlia over this
               context): the first two conjuncts are D1 / D2; the slot one from the chain b < ATOP < ac_lo < sp <= hn *)
            split; [exact D1|]. split; [exact D2|]. split; [| exact I].
            first [ (clear - BB ALO ALS SPLO HNS K0R; lia) | lia ].
          - unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3|]. rewrite vcells_size.
            cbn [disjoint_from]. unfold VSIZE. split; [lia| exact I]. }
        split; [exact FRM3|].
        split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
                first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU03 | exact WM03 | exact WA
                      | exact SI ]|].
        split; [exact DI1|]. split; [exact MF1|].
        split; [intros a _ _ W; apply WM03; exact W|].
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k1 p1 n1] eqn:EN.
          cbn in HK, EP |- *. subst k1 p1. reflexivity. }
        split; [| replace (hn =? 0) with false by (symmetry; apply Z.eqb_neq; exact HNZ); reflexivity].
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
    - (* ======== miss: create one ======== *)
      rewrite HG in NC2. cbn [H_hget.hget_p H_hget.hget_n] in NC2 |- *. rewrite HG. cbn [H_hget.hget_p].
      destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
      (* the opened invariant at dsl_zalloc's call: memory m2, the D-state d1, V's cells after the read *)
      assert (FRM2 : rw_cells psegs m2 sp (flo ++ C8 hv0 :: fhi)).
      { eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02|]. cbn [disjoint_from]. unfold VSIZE in *.
        repeat split; lia. }
      pose proof (FR2 _ NC2) as FRW2.
      assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in FRW2.
        pose proof (stk_release psegs m2 (ac_lo F) (sp + -64) _ ST2 FRW2 ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -64 + Z.of_nat 64) with sp in X by lia.
        pose proof (stk_release psegs m2 (ac_lo F) sp _ X FRM2 ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WA : warmA F [(sp - 80, sp); (V_A F + 16, V_A F + 24)] []).
      { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
        right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv).
      { eapply minvo_closeW; [exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| |
                               exact (SZ0K m2 MU02)| | exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KAr
                             | exact KH| exact KT| exact KBl| exact KPg| exact KCf| exact KSc| exact KAn].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
      (* ==== not found: dsl_zalloc(V, 112) (A_wantinfWA.wi_missA, then A_sitesA.zalloc_siteA) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_missA.
      all: lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
           | |- _ => first [ assumption | (unfold zu64; lia) | lia ]
           end.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zalloc_siteA RESV LIB hp AI glob_shzA) with (n := 112).
        all: first [ exact MSETF | exact (ll_frameA _ _ LAWS) | exact (ll_arenaA _ _ LAWS) | exact GS_FRAME
                   | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE
                   | exact ACI_BUF | exact AOK | exact FP | exact MO2 | exact RSV | exact ST2 | idtac ].
        all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *.
        all: first [ lia | idtac ].
        pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in *.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
        exact S2. }
      cbv beta. intros [ok d2] s2 RNG2 ms3 [FPLE2 PO2].
      destruct PO2 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
      pose proof ZC as (MI3 & STA3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                        & FRK3 & PR23 & ZP3).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & (PEN2m & PEN2r)).
      rewrite (ret_pc_even OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_ZALLOC)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.A_WI_RET_ZALLOC; cbn; lia).
      (* the frames ride through the allocator (they lie at or above its call's sp) *)
      assert (FRM3 : rw_cells psegs m3 sp (flo ++ C8 hv0 :: fhi)) by (apply (FRK3 _ _ FRM2); lia).
      assert (FRW3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m3 (wz 0)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_frameA in *. apply (FRK3 _ _ FRW2).
        - lia.
        - cbn [cells_size csize Nat.add]. lia. }
      destruct (stk_split psegs m3 (ac_lo F) (sp + -64) (ac_sp F) STA3 ltac:(lia)) as [ST3 _].
      (* the arm-level preservation and the callers' writability up to here *)
      assert (PR03 : presFA AI F (winVA F) m m3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR23].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
      assert (WR03 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                       wview psegs m3 (wa a) <> None).
      { intros a Ha (b & Hb & Hr) W. apply WM02 in W.
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -64) m2 m3
                        AOK HP2 ZP3 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
        exact W. }
      (* penvA through the allocator (A_ksiteA.penvA_m_zkeepA) *)
      destruct ok; cbn [negb].
      + (* ======== granted: the create path ======== *)
        destruct CASE as (p & A & -> & -> & BR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BLK3 & RA3 & RSA3).
        set (c2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
        set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112)) in *.
        (* the model's two choices: dsl_u8 reads (A_hsiteA.u8_simA) *)
        cbv beta iota delta [negb].
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 8)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 8));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (DslPrimD.dsl_choice 5)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.choiceDA 5));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) d2 c2 REL3 WF3)
          as (B1 & R4 & W4 & K4).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.u8_simA hp (ac_pay F) (ac_cfg F) _ _ R4 W4)
          as (B2 & R5 & W5 & K5).
        (* the fresh z_stream q = A + 16 in the granted block *)
        set (q := A + 16) in *.
        pose proof BR as (BK & BN0 & BTOP & B16).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
        assert (INQ : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
        { apply in_or_app. left. apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG2 (psa_m s2)
                    (LBa F ((p, A, 16 + 112) :: LA) LBL) m3 p A (16 + 112) q 112 HP3 INQ ltac:(unfold q; lia)
                    ltac:(unfold q; lia) ltac:(lia)) as (SHQ & _ & RQ & _).
        assert (SZQ : shz0 psegs m3 q 112)
          by abstract (apply shz_al_shz0W; [unfold q; lia| lia| unfold q; Z.div_mod_to_equations; lia| exact SHQ]).
        assert (RQS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) 14).
        { abstract (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSA3| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB, q;
            rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia). }
        change (Z.to_nat 112) with 112%nat in BLK3.
        assert (BLK3' : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); CB 8 (repeat (Z_to_bv 8 0) 8);
                                               CB 8 (repeat (Z_to_bv 8 0) 8); CB 8 (repeat (Z_to_bv 8 0) 8);
                                               CB 24 (repeat (Z_to_bv 8 0) 24)]).
        { pose proof (rw_cells_split_CB psegs m3 q [] 112 (repeat (Z_to_bv 8 0) 112) [] [64; 8; 8; 8; 24]%nat) as X.
          cbn [app] in X. specialize (X BLK3 eq_refl). exact X. }
        pose proof (ll_fa_readyA _ _ LAWS m3 d1 (pws (set_pc c (u8_pc c))) LA LBL LR3) as FAR3.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
        (* r2 speed (         ,     ): wi_hooksA's three arithmetic premises on q, each from the one fact it needs (the
           block's band BK and its alignment B16), so the choice block below closes them by assumption, not by lia over
           this context. The band's two layout constants are written in decimal: the same numerals as wi_hooksA's hex *)
        assert (QPOS : 0 < q) by (clear - BK; unfold q; lia).
        assert (QAL8 : q mod 8 = 0) by (clear - B16; unfold q; Z.div_mod_to_equations; lia).
        assert (QBAND0 : (AddrA.img_hi <= q /\ q + 112 <= 2147446784) \/ (17594333495296 <= q /\ q + 112 <= ATOP))
          by (clear - BK; unfold q; lia).
        (* ==== the hooks (A_wantinfWA.wi_hooksA) ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_hooksA with (q := q) (lo := ac_lo F).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, _ => idtac
             (* r2 speed (         ,     ): the exact / assumption / rngkx choices first, the lia ones last, so a goal
                another choice closes never waits on a failing lia over this context *)
             (* k42 goal list: lo + 64 <= sp, ATOP <= lo, sp <= 2^64 are H64 / HAT / HSP (assumption); the one rng
                goal the choices reach is the image's (FIMG), so FIMG is tried before the stack's FSTKk *)
             | |- _ => first [ assumption | exact SZQ | exact FAR3 | exact MI3 | exact BLK3'
                             | (rngkx FPLE2 FIMG)
                             | (rngkx FPLE2 FSTKk)
                             | (unfold zu64; lia) | (unfold q; lia) | (unfold q; Z.div_mod_to_equations; lia)
                             | idtac ]
             end.
        intros m4 z10 z11 z12 MU4 WM4 MI4 BLK4.
        (* the opened invariant after the grant (m3, d2, c2, the grown arena) *)
        assert (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { apply (ll_arenaA _ _ LAWS m3 d2 (pws c2) LA LBL d1 p A (16 + 112)); try reflexivity. exact LR3. }
        assert (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3g|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          assert (EP2 : d_prog d2 = d_prog d) by exact KPg. assert (EC2 : d_cfg d2 = d_cfg d) by exact KCf.
          rewrite EBUF, EP2, EC2. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH | exact ACI_BUFH_SO
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        (* the reads' premises at m3 (ArmReadA.rd_pre_ofA), then through the hooks' stores *)
        assert (PLP2 : 0 < zlength (d_prog d2)) by (change (d_prog d2) with (d_prog d1); rewrite KPg; exact PLP).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 AOK
                    (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO3))) PLP2)
          as (WFC3 & PRE3 & PB3 & SHB3 & SZV3' & SZP3 & RVA3 & RPA3 & VIMA3 & PLP3).
        assert (BUFAP : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= A \/ A + (16 + 112) <= ab3_addr (ac_buf F)).
        { pose proof (blk_apart_newW (ac_L F) RNG2 (psa_m s2) m3 (ac_lb F) (LA ++ LBL) (ac_fk F) (ac_buf F) (p, A, 16 + 112)
                        HP3 INB) as X. exact X. }
        rewrite EBUF in BUFAP. unfold ab3_addr, ab3_size in BUFAP. cbn [fst snd] in BUFAP.
        assert (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F).
        { destruct VFK as (cf & INF & VSZ).
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INQ INF'
                      ltac:(discriminate)) as [DJ|DJ]; cbn in DJ; unfold V_A, A_V_OFF, A_V_SIZE in *;
            (* r2 speed (         ,     ): the block apartness DJ and V's size VSZ are all this needs (k38: 2.0 s u) *)
            first [ (clear - DJ VSZ; lia) | lia ]. }
        assert (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64) by (unfold q, SHB; lia).
        unfold VSIZE in *.
        assert (V4 : VAT psegs m4 (V_A F) c2).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
          cbn [disjoint_from]. unfold VSIZE. split; [unfold q; lia| exact I]. }
        assert (PB4 : u8ro psegs m4 (mv_prog c2) (to_bytes (d_prog d2))).
        { eapply u8ro_transport; [exact PB3| exact MU4|]. cbn [disjoint_from]. split; [| exact I].
          unfold to_bytes. rewrite length_map. change (d_prog d2) with (d_prog d1). change (mv_prog c2) with (mv_prog c).
          rewrite KPg, E1. unfold zlength in *. unfold q. clear - BUFAP IB1 IB2 IB3. lia. }
        assert (SZV4 : shz0 psegs m4 (V_A F) 648).
        { unfold shz0 in *. eapply u8ro_shadow_keepW2; [exact SZV3'| exact MU4| lia| | exact QBAND].
          rewrite repeat_length. apply shadow_end_bandW; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; clear - RVA; lia. }
        assert (PR3 : 0 <= mv_prog c2 /\ mv_prog c2 + mv_prog_len c2 <= 2 ^ 47)
          by (unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia).
        assert (SZP4 : shz psegs m4 (mv_prog c2) (mv_prog_len c2)).
        { destruct SZP3 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
          eapply u8ro_shadow_keepW2; [exact SZU0| exact MU4| lia| | exact QBAND].
          unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
          pose proof (nshz_pos (mv_prog c2) (mv_prog_len c2) ltac:(lia) ltac:(lia)) as NP.
          pose proof (shadow_end_bandW (mv_prog c2) (mv_prog_len c2) ltac:(lia) ltac:(lia) ltac:(lia)) as SE.
          clear - NP SE. lia. }
        (* ==== the two inlined choices (A_wantinfWA.wi_choiceA), to inflateInit2_'s entry ==== *)
        exact (want_inf_tail_choiceW F RNG d s m c LA LBL errv hn sp flo fhi hv0 x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR PLP ROOM RSV FRM FSZ SPT SP16 SPLO HNS HN8 RA2 FRM0 MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS FRB H64 HAT HSP STL FSTKk d1 EG REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT WFC PRE PB SHB0 SZV0 SZP0 RVA RPA VIMA PLP' m1 MU1 WM1 MI1 ST1 FR1 SHB1 DJF V1 WFc ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MU2 WM2 MI2 V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2 FRM2 FRW2 STA2 WA SI MO2 s2 RNG2 FPLE2 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 p A BR LIVE V3 REL3 WF3 CH3 SCR3 HP3 LR3 BLK3 RA3 RSA3 MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3 SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRM3 FRW3 ST3 PR03 WR03 B1 R4 W4 K4 B2 R5 W5 K5 BK BN0 BTOP B16 INQ SHQ RQ SZQ RQS BLK3' FAR3 QPOS QAL8 QBAND0 m4 z10 z11 z12 MU4 WM4 MI4 BLK4 LR3g MO3 PLP2 WFC3 PRE3 PB3 SHB3 SZV3' SZP3 RVA3 RPA3 VIMA3 PLP3 BUFAP VQ QBAND V4 PB4 SZV4 PR3 SZP4).
      + (* ======== refused: return 0 (A_wantinfWA.wi_nullA) ======== *)
        destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
        cbv beta iota delta [negb].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.implMDA_retD'.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_nullA.
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST3 | exact FRW3 | exact MI3
                             | (rngkx FPLE2 FSTKk)
                             | idtac ]
             end.
        all: try (clear - ALS SPLO; lia).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wantinfWA.wi_retA. intros STF. cbv beta. cbn [snd].
        split; [exact FPLE2|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_wisiteS.wiA_postA.
        exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m3, (set_pc c (u8_pc c)), 0, hv0.
        split; [reflexivity|]. split; [exact FRM0|].
        split.
        { exists LA, LBL, errv.
          split; [exact V3|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          rewrite KPg, KCf, EBUF. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH | exact ACI_BUFH_SO
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        split; [exact FRM3|]. split; [exact PR03|].
        split; [exact DI1|]. split; [exact MF1|]. split; [exact WR03|].
        split; [reflexivity| intros _; reflexivity].
  Qed.
End WisiteA.
