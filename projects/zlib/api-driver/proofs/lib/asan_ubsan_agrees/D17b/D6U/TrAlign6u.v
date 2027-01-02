(* reloc14 4ab769061685f562aec5e4a9d6ac2221 *)
(*         (Part D, unit E, E8b,           ): _tr_align on the dsl image (D6U, set 15) as a callee contract in the trees
   framework of TrSmall6u / TrApi6u: [tr_align_run6u] (the shape of tr_flush_bits_run6u) and its proof
   [tr_align_run6u_ok]. _tr_align is a leaf: send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree)
   (code 0, length 7: the compiler folds the code), then a tail jump into the local bi_flush (+_tr_flush_block+0x1f4), whose walk
   [bi_flush_run] is TrSmall6u's tr_flush_bits_run started one instruction later (_tr_flush_bits is `j bi_flush`). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u TrSmall6u.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ------------------------------------------------------------------ *)
(* the contract                                                        *)
(* ------------------------------------------------------------------ *)

Definition A6U_TR_ALIGN : Z := AddrU.f__tr_align.
Definition tr_align_run6u : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word),
    BRH F S p PBL -> ret_ok ra -> BR6u F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_align ds) <= PBL -> UBT S p ->
    getr regs 10 = zw S -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_TR_ALIGN) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ BR6u F mem0 S p PBL m' (tr_align ds)
      /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).

(* ------------------------------------------------------------------ *)
(* the model                                                           *)
(* ------------------------------------------------------------------ *)

Lemma tr_align_eq : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code.
  assert (E1 : arr_get static_ltree_fc END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : arr_get static_ltree_dl END_BLOCK = 7) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. rewrite Z.shiftl_0_l, Z.lor_0_r. rewrite wrap16_mod', Z.mod_small by lia. reflexivity.
Qed.

Lemma bi_flush_pend : forall s, 0 <= ds_bi_valid s <= 16 -> ds_pending s <= ds_pending (bi_flush s).
Proof.
  intros s H. destruct (Z.eq_dec (ds_bi_valid s) 16) as [C1|C1].
  - rewrite bi_flush_eq16 by exact C1. rewrite upd4_pending. lia.
  - destruct (Z_le_gt_dec 8 (ds_bi_valid s)) as [C2|C2].
    + rewrite bi_flush_eq8 by lia. rewrite upd4_pending. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_pending. lia.
Qed.

(* the second byte of a 16-bit store, as TrStored6u.byte1_eq6 *)
Lemma div_mod_byte1' : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eq' : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. intros e nb E. rewrite div_mod_byte1'. apply byte1_eq. exact E. Qed.

(* the 3 bits' carry when they flush: 2 >> (16 - bi_valid) *)
Lemma srl2_val : forall b, 14 <= b <= 16 -> Z.shiftr (wrap16 2) (Buf_size - b) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma srl2_eq : forall b, 14 <= b <= 16 -> zaluw ALU_SRL 2 (0 - b + 16) mod 2 ^ 16 = Z.shiftr (wrap16 2) (Buf_size - b).
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma s2_binv : forall PBL ds, BINV PBL ds -> ds_pending (tr_align ds) <= PBL -> BINV PBL (send_bits (send_bits ds 2 3) 0 7).
Proof.
  intros PBL ds (Hbv & Hbb & Hp) Hroom. rewrite tr_align_eq in Hroom.
  pose proof (sb_nb_range ds 2) as Hnb.
  assert (HB2 : 0 <= ds_bi_valid (send_bits (send_bits ds 2 3) 0 7) <= 16 /\ 0 <= ds_bi_buf (send_bits (send_bits ds 2 3) 0 7) < 2 ^ 16).
  { destruct (Z.le_gt_cases (ds_bi_valid ds) 13) as [A2|A2].
    - rewrite (send_bits_keep_eq ds) by (unfold Buf_size; lia).
      destruct (Z.le_gt_cases (ds_bi_valid ds) 6) as [A1|A1].
      + rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
        rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb). rewrite !upd4_bi_valid, !upd4_bi_buf. lia.
      + rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
        rewrite !upd4_bi_valid, !upd4_bi_buf. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. unfold Buf_size. lia.
    - rewrite (send_bits_flush_eq ds) by (unfold Buf_size; lia).
      rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
      rewrite sb_nb_0 by (rewrite upd4_bi_buf, srl2_val by lia; lia).
      rewrite !upd4_bi_valid, !upd4_bi_buf, srl2_val by lia. unfold Buf_size. lia. }
  pose proof (bi_flush_pend _ (proj1 HB2)) as Hp2.
  unfold BINV. split; [exact (proj1 HB2)|]. split; [exact (proj2 HB2)|]. split; [|lia].
  assert (Hm : forall s v l, ds_pending s <= ds_pending (send_bits s v l)).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T].
    - rewrite send_bits_flush_eq by exact T. rewrite upd4_pending. lia.
    - rewrite send_bits_keep_eq by lia. rewrite upd4_pending. lia. }
  pose proof (Hm ds 2 3) as M1. pose proof (Hm (send_bits ds 2 3) 0 7) as M2. lia.
Qed.

Section Walks.
Variables (F : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z) (ra : word).
Local Abbreviation PB := (p_pending_buf p).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HUB : UBT S p.

Definition bC : cfg := CFG [] [] [EVar 1%nat] [] [].
Definition aC : cfg := CFG [] [] [EVar 1%nat] [AddrU.f_bi_flush] [].
Definition VB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto ].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := fail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_c C fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_c_open C fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* ------------------------------------------------------------------ *)
(* bi_flush (+_tr_flush_block+0x1f4): TrSmall6u.tr_flush_bits_run without its jump    *)
(* ------------------------------------------------------------------ *)

Theorem bi_flush_run : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (bi_flush ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_bi_flush) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (bi_flush ds)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (cell2_hi _ _ _ _ C5936 ltac:(lia) ltac:(lia) ltac:(lia)) as Rhi.
  replace (S + 5936 + 1) with (S + 5937) in Rhi by lia.
  assert (Hlo : 0 <= ds_bi_buf ds mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hhi : 0 <= ds_bi_buf ds / 256 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  destruct (Z.eq_dec (ds_bi_valid ds) 16) as [C1|C1].
  - pose proof Hroom as HR'. rewrite bi_flush_eq16 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
    run_c_open bC 80%nat [false; false; false; false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RFresh]
        [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] [ds_bi_buf ds / 256]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    lazymatch type of Hms with
    | msteps _ _ (mkst ?R _ ?M _) =>
        br_fwd HBR0 M;
        lazymatch goal with
        | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
            exists R, M; split; [rewrite <- P1; exact Hms|];
            split; [eapply BR_eqst; [exact HB|] | fr_weak Hfr]
        end
    end.
    st_eq.
    + f_equal; [f_equal; [lia | symmetry; apply w8_land255] | lia | symmetry; apply w8_hi16; lia].
    + lia.
    + reflexivity.
    + reflexivity.
  - destruct (Z_le_gt_dec 8 (ds_bi_valid ds)) as [C2|C2].
    + pose proof Hroom as HR'. rewrite bi_flush_eq8 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
      run_c_open bC 80%nat [false; false; true; false; false; false; false; false]
          [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RFresh]
          [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] [ds_bi_buf ds / 256]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      lazymatch type of Hms with
      | msteps _ _ (mkst ?R _ ?M _) =>
          br_fwd HBR0 M;
          lazymatch goal with
          | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
              exists R, M; split; [rewrite <- P1; exact Hms|];
              split; [eapply BR_eqst; [exact HB|] | fr_weak Hfr]
          end
      end.
      st_eq.
      * f_equal. lia.
      * reflexivity.
      * rewrite shr8_div by lia. apply Z.mod_small. lia.
      * rewrite szwrap32_small by lia. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_self.
      run_c_open bC 80%nat [false; false; true; true] [RVal (EVar 36)] [(10, EVar 32)]
          [S; 0; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      exists R, mem. split; [rewrite <- P1; exact Hms|]. split; [exact HBR0 | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* _tr_align's own part: the two sends, up to the jump into bi_flush    *)
(* ------------------------------------------------------------------ *)

Local Ltac ta_fin HBR0 Hms Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|];
          split; [eapply BR_eqst; [exact HB|]
                 | split; [rewrite (Hfr 10%bv) by reflexivity; assumption
                          | split; [rewrite (Hfr 1%bv) by reflexivity; assumption | fr_weak Hfr]]]
      end
  end.

(*     (        ): set_* as upd4, for ta_head case 3 (closed; each by destruct s; reflexivity) *)
Lemma set_bi_buf_u4_r30 : forall s v, set_bi_buf s v = upd4 s (ds_pending_buf s) (ds_pending s) v (ds_bi_valid s).
Proof. intros [] v; reflexivity. Qed.
Lemma set_bi_valid_upd4_r30 : forall s A P B V v, set_bi_valid (upd4 s A P B V) v = upd4 s A P B v.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_bi_buf_upd4_r30 : forall s A P B V v, set_bi_buf (upd4 s A P B V) v = upd4 s A P v V.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_pending_upd4_r30 : forall s A P B V v, set_pending (upd4 s A P B V) v = upd4 s A v B V.
Proof. intros [] A P B V v; reflexivity. Qed.
Lemma set_pending_buf_upd4_r30 : forall s A P B V v, set_pending_buf (upd4 s A P B V) v = upd4 s v P B V.
Proof. intros [] A P B V v; reflexivity. Qed.

(*     (        ): ta_head, case 1 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_1 : forall mem ds regs,
  ds_bi_valid ds <= 6 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* both sends keep: bi_buf |= 2 << bi_valid, bi_valid += 10 *)
    rewrite (send_bits_keep_eq ds) by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 by (rewrite upd4_bi_buf; exact Hnb).
    rewrite upd4_bi_buf, upd4_bi_valid, upd4_pending_buf, upd4_pending, upd4_upd4.
    run_c_open aC 80%nat [false; false; true; false; false; true; false] [RVal (EVar 36); RVal (EVar 35)]
        [(10, EVar 32)] [S; 0; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ta_fin HBR0 Hms Hfr.
    st_eq; [reflexivity | reflexivity
           | unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity] | lia].
Qed.

(*     (        ): ta_head, case 2 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_2 : forall mem ds regs,
  ds_bi_valid ds > 6 -> ds_bi_valid ds <= 13 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 A2 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* the 3 bits keep, the 7 flush the old bi_buf *)
    rewrite (send_bits_keep_eq ds) in Hroom |- * by (unfold Buf_size; lia).
    rewrite (send_bits_flush_eq (upd4 _ _ _ _ _)) in Hroom |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 in Hroom |- * by (rewrite upd4_bi_buf; exact Hnb).
    rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4 in Hroom |- *.
    rewrite bi_flush_eq0 in Hroom by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite !upd4_pending in Hroom.
    run_c_open aC 80%nat [false; false; true; false; false; false; false; false; false; false; false; false; false; false; false;
                     false]
        [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)]
        [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    assert (E : (Z.lor (szwrap 16 (ds_bi_buf ds)) (zaluw ALU_SLL 2 (ds_bi_valid ds))) mod 2 ^ 16 = sb_nb ds 2)
      by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
    ta_fin HBR0 Hms Hfr. st_eq.
    + f_equal; [f_equal; [lia | exact (byte0_eq _ _ E)] | lia | apply byte1_eq'; exact E].
    + lia.
    + rewrite Z.mod_0_l by lia. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

(*     (        ): ta_head, case 3 of 3 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma ta_head_r30_3 : forall mem ds regs,
  ds_bi_valid ds > 6 -> ds_bi_valid ds > 13 ->
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs A1 A2 HBR0 Hbinv Hroom P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  rewrite tr_align_eq in Hroom.
    (* the 3 bits flush, the 7 keep *)
    rewrite (send_bits_flush_eq ds) in Hroom |- * by (unfold Buf_size; lia).
    rewrite (send_bits_keep_eq (upd4 _ _ _ _ _)) in Hroom |- * by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite sb_nb_0 in Hroom |- * by (rewrite upd4_bi_buf, srl2_val by lia; lia).
    rewrite ?upd4_bi_buf, ?upd4_bi_valid, ?upd4_pending_buf, ?upd4_pending, ?upd4_upd4 in Hroom |- *.
    rewrite bi_flush_eq8 in Hroom by (rewrite upd4_bi_valid; unfold Buf_size; lia).
    rewrite !upd4_pending in Hroom.
    run_c_open aC 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; true;
                     false; true; false]
        [RVal (EVar 36); RVal (EVar 35); RVal (EVar 33); RVal (EVar 34)]
        [(10, EVar 32)] [S; PB; ds_pending ds; ds_bi_buf ds; ds_bi_valid ds] NoVals. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    assert (E : (Z.lor (szwrap 16 (ds_bi_buf ds)) (zaluw ALU_SLL 2 (ds_bi_valid ds))) mod 2 ^ 16 = sb_nb ds 2)
      by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
    ta_fin HBR0 Hms Hfr.
    (*     (        ): the machine state's set_* chain to upd4 form by rewriting (st_eq's change was 4 s) *)
    rewrite (set_bi_buf_u4_r30 ds).
    repeat first [ rewrite set_bi_valid_upd4_r30 | rewrite set_bi_buf_upd4_r30 | rewrite set_pending_upd4_r30
                 | rewrite set_pending_buf_upd4_r30 | rewrite upd4_pending_buf | rewrite upd4_pending
                 | rewrite upd4_bi_buf | rewrite upd4_bi_valid | rewrite upd4_upd4 ].
    st_eq.
    + f_equal; [f_equal; [lia | exact (byte0_eq _ _ E)] | lia | apply byte1_eq'; exact E].
    + lia.
    + apply srl2_eq. lia.
    + rewrite szwrap32_small by lia. unfold Buf_size. lia.
Qed.

Lemma ta_head : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m1,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom)
           (mkst R ((waddr! AddrU.f_bi_flush) : word) m1 s6u_rom)
    /\ BR6u F mem0 S p PBL m1 (send_bits (send_bits ds 2 3) 0 7)
    /\ getr R 10 = zw S /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs HBR0 Hbinv Hroom P10 P1.
  (*     (        ): which case, by lia (no rewriting of the goal) *)
  assert (R30D : ((ds_bi_valid ds <= 6)) \/ ((ds_bi_valid ds > 6) /\ (ds_bi_valid ds <= 13)) \/ ((ds_bi_valid ds > 6) /\ (ds_bi_valid ds > 13))) by lia.
  destruct R30D as [R30D1_1 | [[R30D2_1 R30D2_2] | [R30D3_1 R30D3_2]]].
  - exact (ta_head_r30_1 mem ds regs R30D1_1 HBR0 Hbinv Hroom P10 P1).
  - exact (ta_head_r30_2 mem ds regs R30D2_1 R30D2_2 HBR0 Hbinv Hroom P10 P1).
  - exact (ta_head_r30_3 mem ds regs R30D3_1 R30D3_2 HBR0 Hbinv Hroom P10 P1).
Qed.

Theorem tr_align_run : forall mem ds regs,
  BR6u F mem0 S p PBL mem ds -> BINV PBL ds -> ds_pending (tr_align ds) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BR6u F mem0 S p PBL m' (tr_align ds)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros mem ds regs HB HI HR P10 P1.
  destruct (ta_head mem ds regs HB HI HR P10 P1) as (R1 & m1 & Hms1 & HB1 & A10 & A1 & Hfr1).
  pose proof (s2_binv PBL ds HI HR) as HI2.
  assert (HR2 : ds_pending (bi_flush (send_bits (send_bits ds 2 3) 0 7)) <= PBL) by (rewrite <- tr_align_eq; exact HR).
  destruct (bi_flush_run m1 _ R1 HB1 HI2 HR2 A10 A1) as (R2 & m2 & Hms2 & HB2 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [rewrite tr_align_eq; exact HB2|].
  intros r Hr. rewrite (Hfr2 r Hr), (Hfr1 r Hr). reflexivity.
Qed.

End Walks.

Theorem tr_align_run6u_ok : tr_align_run6u.
Proof.
  unfold tr_align_run6u, A6U_TR_ALIGN. intros F mem0 mem S p PBL ds ra regs HL Hret HB HI HR HU P10 P1.
  replace (zw AddrU.f__tr_align) with ((waddr! AddrU.f__tr_align) : word) by (apply bv_eq; reflexivity).
  eapply tr_align_run; eassumption.
Qed.

End FXG.
