(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/D6A/TrAlign6a.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/D6A/TrAlign6a.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   Hand rows: Hypothesis HRI's 11-15 image range literal (decimals) is the span form rng RNG AddrA.img_lo (AddrA.img_hi -
   AddrA.img_lo) (                 ); the shadow-base reads restated after unfold cell, A_SHGOT, A_SHVAR, SHB use r2
   ShadowA's names AddrA.a___asan_memcpy_2 (.got slot) and AddrA.d___asan_shadow_memory_dynamic_address (11-15 decimals in
   the 11-15 text). Same names. *)
(* reloc14 011f550bc583ec33818f57117e3ba149 *)
(*                    (ASan deflate kit): _tr_align on the dsl ASan image, proving TrAlignApi6a.tr_align_run6aF.
   D6U/TrAlign6u's walk, re-run on the ASan code (AddrA.f__tr_align, 1180 bytes): send_bits(STATIC_TREES << 1, 3),
   send_code(END_BLOCK, static_ltree) (code 0, length 7: the compiler folds the code) and bi_flush, all inlined, in a
   16-byte frame that saves ra; every load and store of the state and the pending buffer is behind a shadow check whose
   byte is 0 over shz0 (ShadowSym.sh_rd), as TrSmall6a. The walk runs in the footprint form (E1/SymEx2F's symexF):
   each access is placed in one of the caller's rng facts by symexF_acc_hook0 below. Four paths, by bi_valid: <= 5
   (both sends keep, bi_flush puts a byte), 6 (both keep, bi_flush puts a short), 7 - 13 (the 7 bits flush, bi_flush
   puts nothing), >= 14 (the 3 bits flush, bi_flush puts a byte). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TrAlignApi6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** * The model (TrAlign6u's lemmas) *)

Lemma tr_align_eqA : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code.
  assert (E1 : arr_get static_ltree_fc END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : arr_get static_ltree_dl END_BLOCK = 7) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma sb_nb_0A : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. rewrite Z.shiftl_0_l, Z.lor_0_r. rewrite wrap16_mod', Z.mod_small by lia. reflexivity.
Qed.

Lemma div_mod_byte1A : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eqA : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. intros e nb E. rewrite div_mod_byte1A. apply byte1_eq. exact E. Qed.

(* the 3 bits' carry when they flush: 2 >> (16 - bi_valid) *)
Lemma srl2_valA : forall b, 14 <= b <= 16 -> Z.shiftr (wrap16 2) (Buf_size - b) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma srl2_eqA : forall b, 14 <= b <= 16 -> zaluw ALU_SRL 2 (0 - b + 16) mod 2 ^ 16 = Z.shiftr (wrap16 2) (Buf_size - b).
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma arr_set_congrT : forall (A A' : arr) (i i' v v' : Z), A = A' -> i = i' -> v = v' -> arr_set A i v = arr_set A' i' v'.
Proof. intros; subst; reflexivity. Qed.

(** * The footprint facts, in the forms the walk's addresses take (TrStored6a's) *)

Lemma shz_rng_divA : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

Section WalkTA.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HBR0 : BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_align ds) <= PBL.
Hypothesis HUB : UBT S p.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HSP : shz0 s6a_segs mem PB PBL.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HAP : amem_rng PB PBL.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : call_frame F mem S PB PBL sp FB_FRAME6a.
Hypothesis HSPH : HIGHMEM_LO + FB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Hypothesis HRF : rng RNG (sp - FB_FRAME6a) FB_FRAME6a.
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HRP : rng RNG PB PBL.
Hypothesis HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)).

Lemma HRF' : rng RNG (sp - 16) 16.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB' & _). apply shz_rng_divA; [lia | lia | exact HRPs]. Qed.

(* each access of the walk, in its object's rng fact: a shadow byte in the state's or the pending buffer's shadow, the
   frame, the pending buffer, the state, else the image (the shadow-base cells) *)
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ HRPd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* BR across this walk's stores: TrSmall6a's br_fwdA *)
Local Ltac br_fwdA HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdA HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ + -8 =>
              pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                            ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE in *; lia)
                            ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; intros x Hx;
                                  match goal with Hs : sub_franges F _ 16 |- _ => apply Hs end; lia)) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac br_finishA Hms P1 Hfr :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdA HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | ]
      end
  end.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* the model's upd4 projections and compositions: in the goal, and in the room fact H to plain arithmetic *)
Local Ltac u4red H :=
  rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4;
  rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4 in H.
Local Ltac room H := try (unfold upd4 in H; cbn in H).

Definition RDA : list (option expr) :=
  [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 35);
   RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)].

Theorem tr_align_runA : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_align) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (tr_align ds)
    /\ (forall r : reg, reg_in r TA_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  pose proof (sb_nb_range ds 2) as Hnb.
  pose proof Hroom as HR0. rewrite tr_align_eqA in HR0 |- *.
  (* the first send's new bi_buf, as the walk computes it *)
  assert (E : (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv)) mod 2 ^ 16 = sb_nb ds 2)
    by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
  destruct (Z.le_gt_cases bv 6) as [A1|A1]; [|destruct (Z.le_gt_cases bv 13) as [A2|A2]].
  - (* both sends keep: bi_buf |= 2 << bi_valid, bi_valid += 10 *)
    rewrite (send_bits_keep_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf; exact Hnb).
    u4red HR0.
    destruct (Z.eq_dec bv 6) as [B6|B6].
    + (* bi_valid 16: bi_flush puts a short *)
      rewrite bi_flush_eq16 in HR0 |- * by (rewrite upd4_bi_valid; lia).
      u4red HR0.
      room HR0.
      run 120%nat [false; false; true; false; true; false; false; false; false; false; false; false; true]
          RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      all: try lia. all: try reflexivity.
      apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | rewrite E; symmetry; apply w8_land255_a] | lia
                            | apply byte1_eqA; exact E].
    + (* bi_valid 10 - 15: bi_flush puts a byte *)
      rewrite bi_flush_eq8 in HR0 |- * by (rewrite upd4_bi_valid; lia).
      u4red HR0.
      room HR0.
      run 120%nat [false; false; true; false; true; false; true; false; false; false; false; false; false; false]
          RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      all: try lia. all: try reflexivity.
      * apply arr_set_congrT; [reflexivity | lia | rewrite E; reflexivity].
      * rewrite Z.mod_small by (pose proof (Z.mod_pos_bound (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv) / 2 ^ 8) (2 ^ 8)
                                               ltac:(lia)); lia).
        rewrite div_mod_byte1A, E, Z.shiftr_div_pow2 by lia. reflexivity.
  - (* the 3 bits keep, the 7 flush the new bi_buf; bi_flush puts nothing *)
    rewrite (send_bits_keep_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf; exact Hnb).
    u4red HR0.
    rewrite bi_flush_eq0 in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    u4red HR0.
    room HR0.
    run 120%nat [false; false; true; false; false; false; false; false; false; false; false; false; true; true]
        RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    all: try lia. all: try reflexivity.
    + apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | rewrite E; symmetry; apply w8_land255_a] | lia
                          | apply byte1_eqA; exact E].
    + rewrite Z.mod_0_l by lia. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
  - (* the 3 bits flush, the 7 keep; bi_flush puts a byte *)
    rewrite (send_bits_flush_eq ds) in HR0 |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0A in HR0 |- * by (rewrite upd4_bi_buf, srl2_valA by lia; lia).
    u4red HR0.
    rewrite bi_flush_eq8 in HR0 |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    u4red HR0.
    room HR0.
    run 160%nat [false; false; false; false; false; false; false; false; false; false; true; false; true; false; false;
                 false; false; false; false; false]
        RDA [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] NoVals.
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    all: try lia. all: try reflexivity.
    + apply arr_set_congrT; [apply arr_set_congrT; [apply arr_set_congrT; [reflexivity | lia | exact (byte0_eq _ _ E)]
                                                   | lia | apply byte1_eqA; exact E] | lia |].
      rewrite szwrap32_small by lia. rewrite srl2_eqA by lia. reflexivity.
    + assert (B : bv = 14 \/ bv = 15 \/ bv = 16) by lia.
      destruct B as [B|[B|B]]; rewrite B; reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

End WalkTA.

Theorem tr_align_run6aF_ok : tr_align_run6aF.
Proof.
  unfold tr_align_run6aF, A6A_TR_ALIGN. intros.
  replace (zw AddrA.f__tr_align) with ((waddr! AddrA.f__tr_align) : word) by (apply bv_eq; reflexivity).
  eapply tr_align_runA; eassumption.
Qed.

End FXG.
