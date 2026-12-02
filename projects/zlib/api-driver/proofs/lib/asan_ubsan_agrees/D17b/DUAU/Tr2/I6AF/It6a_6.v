(*                      SPEED edition 2 for           (helper of                         ), proof only, statements
   SAME: the ASan twins'     /      methods: the It6a_6 twin's access hook, keep_arith and guards (        ), the
   It6a_24 twin's text-local open symexF and closers (        ), word for word; blk_STT's four walks with one access /
   stack-region goal per sentence; Proof-using pins from Set Suggest Proof Using over          's 7e073ad1. *)
(*                      SPEED edition for           (helper of                         ), proof only, statements SAME: the second case of blk_STT, 2 walks in one sentence (14.0 s u in p1c), as one bullet per case with the all: tail in each. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             It6a_6 re-walked onto the both image (ASan + UBSan).
   The both sort loop: stops + 0x504 (entry), + 0x53c (head), + 0x5f8 (after). The both code keeps no lens cursor:
   a trip forms &lens[lo + k] from s6 + 2 a7. Registers of a trip: a7 = k, a6 = &offs[0] and the constants [STk]
   (t0 = ~offs, t1 = lens & 1, t2 = ~lens, t3 = 16, t4 = codes, t5 = (work != NULL)). A symbol with len <> 0 passes
   thirteen branches (ASan five): the wrap and alignment checks of the lens pointer, len <= 16, the wrap check of
   &offs[len], and for &work[offs[len]]: no wrap below work, the NULL consistency (`seqz; xor; beqz`), work not NULL,
   2-aligned; all closed from itb and the model's facts. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's sort (            +0x4c4 .. +0x57c): for each symbol with a
   non-zero length l, work[offs[l]++] = sym. Three shadow checks per such symbol, all shz0 (lens and work in the state
   block, offs in the frame). The model: ItableModel.itm_sort_k; the work index stays below 288 by the model's
   it_sort_ok (it_safe_sort), which the loop takes as a premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_5.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           SPEED edition 2: the It6a_6 twin's block below, word for word (         l.25-83) *)
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed.
   (         , helper under               this block word for word from            's            , as in its It6a_1) *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.
(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed.
   (           this block word for word from            's              ; used in guards below) *)
Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].
(*           SPEED edition 2: the It6a_24 twin's block below, word for word (         l.139-253) *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(* the access goals after one context cut (Z arithmetic and rng facts only), the plain closer as the fallback *)
Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].
(*      (           ): one goal per sentence for the access / stack-region assertions (                   ): the
   per-goal parts of obF_acc and obF_sok *)
Local Ltac obA1 :=
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; symexF_acc ] | (cbv beta iota; symex_cbn; try symexF_acc) ].
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(*           SPEED edition 2: the conjunct tags. obT tags one goal @id Prop (no new name); obGA / obGS untag ONE
   goal and run obA1 / obS1 on it *)
Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G; obA1 end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.

(** a u16 store into offs[l] updates OFSM *)
Lemma OFSM_set : forall F m ofs l v, OFSM F m ofs -> arr_len ofs = 16 -> 1 <= l < 16 -> 0 < F -> F + 160 <= 2 ^ 60 ->
  OFSM F (wbytes m (zw (F + 96 + 2 * l)) (Z_to_le_bytes 2 v)) (arr_set ofs l (wrap16 v)).
Proof.
  intros F m ofs l v (Hc & Hb) Hlen Hl HF0 HF1. split.
  - intros i Hi. destruct (Z.eq_dec i l) as [->|Hne].
    + rewrite arr_get_set_same by lia. apply (cell_mod s6a_segs _ _ 2 v); [apply cell_write_same; lia|].
      rewrite wrap16_mod. change (8 * Z.of_nat 2) with 16. apply Z.mod_mod. lia.
    + rewrite arr_get_set_other by lia.
      apply cell_write_other; [exact (Hc i Hi) | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes; cbn; lia |
                               rewrite length_Z_to_le_bytes; cbn; lia].
  - intros i Hi. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | exact (Hb i Hi)].
Qed.

(** KCb with s9 (x25) given anew *)
Definition kcb_list25 : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 27]%bv.
Lemma KCb_frame25 : forall spb s1 pb S lo c c' F cty regs R L,
  forallb (fun k => negb (reg_in k L)) kcb_list25 = true -> KCb spb s1 pb S lo c F cty regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> getr R 25 = zw c' -> KCb spb s1 pb S lo c' F cty R.
Proof.
  intros spb s1 pb S lo c c' F cty regs R L HL HK Hfr H25.
  unfold kcb_list25 in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCb in *.
  repeat match goal with |- _ /\ _ => split end;
  first [ exact H25 | match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto ].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC6 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAU.f_inflate_table + 0x53c)); (addr! (AddrAU.f_inflate_table + 0x5f8))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.
(* from the sort entry on, s9 holds codes << 32 *)
Local Notation KC2 := (KCb spb s1 pb S lo (codes * 4294967296) F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B. Let Hl15 := ib_l15 _ _ _ _ _ _ _ _ B.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
(* the It6a_6 twin's     (         ): guards tries keep_arith first; the original whole-context tactics follow *)
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ =>
  first [solve [keep_arith; brc] | solve [keep_arith; mlia] | brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
(* a u16 read of offs[j] from OFSM *)
Local Ltac ofs_rd Hoc Hob :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = arr_get ?A ?j =>
      let Hc := fresh "Hc" in
      pose proof (Hoc j ltac:(lia)) as Hc; replace (F + 96 + 2 * j) with a in Hc by lia;
      eapply (cell_read_at sg m a 2 (arr_get A j) (arr_get A j) Hc);
      change (8 * Z.of_nat 2) with 16; rewrite Z.mod_small; [reflexivity | pose proof (Hob j ltac:(lia)); lia]
  end.

(** a u16 store into work keeps the invariant, work updated *)
Lemma ITM_wk_store : forall m cnt wk tb nxt bt SV o v,
  IM m cnt wk tb nxt bt SV -> SVin SV -> 0 <= o < 288 ->
  IM (wbytes m (zw (S + 808 + 2 * o)) (Z_to_le_bytes 2 v)) cnt (arr_set wk o (wrap16 v)) tb nxt bt SV.
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
  intros m cnt wk tb nxt bt SV o v H HSV Ho.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 2 v) = 2%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    do 2 apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split.
  { apply (cells_ext_mod s6a_segs _ _ _ _ _ (fun i => if Z.eqb i o then v else arr_get wk i));
      [exact (cells_write_cell s6a_segs m (S + 808) 2 2 288 (arr_get wk) o v Cw ltac:(lia) Ho ltac:(lia) ltac:(lia))|].
    intros i Hi. cbv beta. destruct (Z.eq_dec i o) as [->|Hne].
    - rewrite arr_get_set_same by lia. rewrite Z.eqb_refl. rewrite wrap16_mod. change (8 * Z.of_nat 2) with 16.
      apply Z.mod_mod. lia.
    - rewrite arr_get_set_other by lia. replace (i =? o) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  split; [rewrite arr_len_set; exact Lw|].
  split; [intros i Hi; rewrite arr_get_set; destruct (_ && _); [apply wrap16_range | apply Bw; exact Hi]|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o' w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

(* the sort loop's constant registers on the both image: t0 = ~offs, t1 = lens & 1, t2 = ~lens, t3 = 16, t4 = codes,
   t5 = (work != NULL) *)
Definition STk (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (F + 96)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (2 ^ 64 - 1 - (S + 168 + 2 * lo)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw codes
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1.
Local Ltac stk_destr HC := destruct HC as (C5 & C6 & C7 & C28 & C29 & C30).

(* the u16 read of lens[lo + k] at s6 + 2 a7 *)
Local Ltac lens_rd Clens k :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = _ =>
      eapply (u16_read_at sg m (S + 168) 320 (arr_get lens) (lo + k) a _ Clens);
        [ lia | pose proof (Hblens (lo + k) ltac:(lia)); lia | change (2 ^ 1) with 2; lia | reflexivity ]
  end.
(* the both NULL-consistency check of &work[..]: 1 xor (p < 1) is not 0 *)
Local Ltac nz_xor :=
  lazymatch goal with
  | |- Z.lxor _ _ <> 0 => rewrite (proj2 (Z.ltb_ge _ _)) by lia; cbv; discriminate
  end.

(** STT: one symbol of the sort at +0x53c (a7 = k, a6 = &offs[0], the constants [STk]) *)
Lemma blk_STT : forall k m cnt wk tb nxt bt SV ofs regs,
  KC2 regs -> IM m cnt wk tb nxt bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.OFSM F m ofs -> 0 <= k < codes -> STk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k) <> 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ofs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k)) < 288) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x53c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes =? k + 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x5f8)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x53c)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ m' = (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k) =? 0 then m
            else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96 + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k)))
                                  (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ofs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k)) + 1)))
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808 + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get ofs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get lens (lo + k)))) (Z_to_le_bytes 2 k))
   /\ KC2 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (k + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 17; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hs1.
  fpi_facts FPI.
  intros k m cnt wk tb nxt bt SV ofs regs HK HM HO Hk HC H17 H16 Hob.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  destruct HO as (Hoc & Hobd).
  set (l := arr_get lens (lo + k)) in *.
  assert (Hl : 0 <= l <= 15) by (subst l; pose proof (Hblens (lo + k) ltac:(lia)); pose proof (Hl15 k ltac:(lia)); lia).
  pose proof HK as HK'. kcb_destr HK. stk_destr HC. pose proof HS as (HS0 & HS1 & HS16).
  destruct (Z.eqb_spec l 0) as [El|El].
  - destruct (Z.eqb_spec codes (k + 1)) as [Ec|Ec].
    + symexF_open s6a_segs itC6 30%nat [false; false; false; true; true] [RVal (ELit 0); RVal (EVar 36%nat)]
          [(22, EVar 32%nat); (17, EVar 33%nat); (29, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (5, EVar 37%nat); (6, ELit 0); (7, EVar 38%nat); (28, ELit 16); (30, ELit 1)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 2^64)]
          NoRegions
          [S + 168 + 2 * lo; k; codes; F + 96; l; 2 ^ 64 - 1 - (F + 96); 2 ^ 64 - 1 - (S + 168 + 2 * lo)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x53c)) : word) m s6a_rom) R HR Hfr Hms.
      (* access: 2 conjuncts, one per sentence, last first *)
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      7: obGA.
      6: obGA.
      (* stack regions: 2 conjuncts, one per sentence, last first *)
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: obF_sc.
      all: try side. all: try lens_rd Clens k. all: try sh_rd. all: try symex_read_auto. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-0" G end.
      all: exists R, m; split; [exact Hms|]; split; [reflexivity|].
      all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [rg HR (17%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
    + symexF_open s6a_segs itC6 30%nat [false; false; false; true; false] [RVal (ELit 0); RVal (EVar 36%nat)]
          [(22, EVar 32%nat); (17, EVar 33%nat); (29, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (5, EVar 37%nat); (6, ELit 0); (7, EVar 38%nat); (28, ELit 16); (30, ELit 1)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 2^64)]
          NoRegions
          [S + 168 + 2 * lo; k; codes; F + 96; l; 2 ^ 64 - 1 - (F + 96); 2 ^ 64 - 1 - (S + 168 + 2 * lo)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x53c)) : word) m s6a_rom) R HR Hfr Hms.
      (* access: 2 conjuncts, one per sentence, last first *)
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      7: obGA.
      6: obGA.
      (* stack regions: 2 conjuncts, one per sentence, last first *)
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: obF_sc.
      all: try side. all: try lens_rd Clens k. all: try sh_rd. all: try symex_read_auto. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-0" G end.
      all: exists R, m; split; [exact Hms|]; split; [reflexivity|].
      all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [rg HR (17%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
  - specialize (Hob El). pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AmF.
    destruct (Z.eqb_spec codes (k + 1)) as [Ec|Ec].
    + symexF_open s6a_segs itC6 50%nat [false; false; false; false; false; false; false; false; false; false; false; true; true]
          [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0)]
          [(22, EVar 32%nat); (17, EVar 33%nat); (29, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (5, EVar 37%nat); (6, ELit 0); (7, EVar 38%nat); (28, ELit 16); (30, ELit 1); (21, EVar 40%nat)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 2^64);
           (39%nat, 288); (40%nat, 2^63)] NoRegions
          [S + 168 + 2 * lo; k; codes; F + 96; l; 2 ^ 64 - 1 - (F + 96); 2 ^ 64 - 1 - (S + 168 + 2 * lo); arr_get ofs l;
           S + 808] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x53c)) : word) m s6a_rom) R HR Hfr Hms.
      (* access: 7 conjuncts, one per sentence, last first *)
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      (* stack regions: 8 conjuncts, one per sentence, last first *)
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      12: obGS.
      11: obGS.
      10: obGS.
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: obF_sc.
      all: try side. all: try lens_rd Clens k. all: try sh_rd. all: try sh_sep. all: try ofs_rd Hoc Hobd. all: try symex_read_auto.
      all: try nz_xor.
      all: try (lazymatch goal with |- ?x mod 2 ^ 1 = 0 =>
                  replace x with (S + 2 * (404 + arr_get ofs l)) by lia; apply (mod2_of_mod16_both _ _ HS16) end).
      all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-1" G end.
      all: exists R; eexists; split; [exact Hms|].
      all: split; [f_equal; [f_equal; f_equal; lia | f_equal; lia]|].
      all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [rg HR (17%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
    + symexF_open s6a_segs itC6 50%nat [false; false; false; false; false; false; false; false; false; false; false; true; false]
          [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0)]
          [(22, EVar 32%nat); (17, EVar 33%nat); (29, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (5, EVar 37%nat); (6, ELit 0); (7, EVar 38%nat); (28, ELit 16); (30, ELit 1); (21, EVar 40%nat)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 2^64); (38%nat, 2^64);
           (39%nat, 288); (40%nat, 2^63)] NoRegions
          [S + 168 + 2 * lo; k; codes; F + 96; l; 2 ^ 64 - 1 - (F + 96); 2 ^ 64 - 1 - (S + 168 + 2 * lo); arr_get ofs l;
           S + 808] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x53c)) : word) m s6a_rom) R HR Hfr Hms.
      (* access: 7 conjuncts, one per sentence, last first *)
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      (* stack regions: 8 conjuncts, one per sentence, last first *)
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      12: obGS.
      11: obGS.
      10: obGS.
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: obF_sc.
      all: try side. all: try lens_rd Clens k. all: try sh_rd. all: try sh_sep. all: try ofs_rd Hoc Hobd. all: try symex_read_auto.
      all: try nz_xor.
      all: try (lazymatch goal with |- ?x mod 2 ^ 1 = 0 =>
                  replace x with (S + 2 * (404 + arr_get ofs l)) by lia; apply (mod2_of_mod16_both _ _ HS16) end).
      all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-1" G end.
      all: exists R; eexists; split; [exact Hms|].
      all: split; [f_equal; [f_equal; f_equal; lia | f_equal; lia]|].
      all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [rg HR (17%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
Qed.

(** the sort loop: from symbol k to codes; (offs, work) follow itm_sort_k *)
Lemma st_loop : forall n k m cnt tb nxt bt SV ofs0 wk0 regs,
  n = Z.to_nat (codes - k) ->
  KC2 regs -> IM m cnt (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_sort_k lens lo k ofs0 wk0)) tb nxt bt SV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.OFSM F m (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_sort_k lens lo k ofs0 wk0)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len ofs0 = 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len wk0 = 288 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_1.SVin SV ->
  0 <= k < codes ->
  snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_sort_ok_k lens lo codes ofs0 288) = true -> STk regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x53c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x5f8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC2 R /\ IM m' cnt (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_sort_k lens lo codes ofs0 wk0)) tb nxt bt SV
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.OFSM F m' (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_sort_k lens lo codes ofs0 wk0))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 17; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hpb Hs1.
  fpi_facts FPI.
  induction n as [|n IH]; intros k m cnt tb nxt bt SV ofs0 wk0 regs En HK HM HO Hlo0 Hlw0 HSV Hk Hok HC H17 H16;
    [lia|].
  pose proof (itm_sort_ok_k_inv lens lo ofs0 wk0 288 k ltac:(lia)
                (itm_sort_ok_k_le lens lo ofs0 288 codes (k + 1) ltac:(lia) Hok)) as (_ & Hob).
  destruct (itm_sort_k_len lens lo k ofs0 wk0) as (Lo & Lw).
  destruct (blk_STT k m cnt (snd (itm_sort_k lens lo k ofs0 wk0)) tb nxt bt SV (fst (itm_sort_k lens lo k ofs0 wk0)) regs
              HK HM HO Hk HC H17 H16 Hob)
    as (R1 & m1 & Hms1 & Em1 & HK1 & A17 & A16 & Hfr1).
  assert (HC1 : STk R1).
  { stk_destr HC. unfold STk. repeat split; (rewrite Hfr1 by reflexivity; assumption). }
  assert (HM1 : IM m1 cnt (snd (itm_sort_k lens lo (k + 1) ofs0 wk0)) tb nxt bt SV
                /\ OFSM F m1 (fst (itm_sort_k lens lo (k + 1) ofs0 wk0))).
  { rewrite (itm_sort_k_step lens lo k ofs0 wk0) by lia. rewrite Em1.
    destruct (itm_sort_k lens lo k ofs0 wk0) as [o w] eqn:Eow. cbn [fst snd] in *.
    unfold sort_body. cbn [negb fst snd].
    destruct (Z.eqb_spec (arr_get lens (lo + k)) 0) as [El|El]; cbn [negb fst snd]; [split; assumption|].
    specialize (Hob El). rewrite Hlo0 in Lo.
    pose proof (Hblens (lo + k) ltac:(lia)). pose proof (Hl15 k ltac:(lia)).
    split.
    - apply ITM_wk_store; [ | exact HSV | lia]. apply (ITM_ofs_store B); [exact HM | exact HSV | lia | lia].
    - apply (OFSM_keep F); [ | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
      apply OFSM_set; [exact HO | exact Lo | lia | lia | lia]. }
  destruct HM1 as (HM1 & HO1).
  destruct (Z.eqb_spec codes (k + 1)) as [Ec|Ec].
  - assert (Ec' : itm_sort_k lens lo codes ofs0 wk0 = itm_sort_k lens lo (k + 1) ofs0 wk0) by (f_equal; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. rewrite Ec'.
    split; [exact HM1|]. split; [exact HO1|]. exact Hfr1.
  - destruct (IH (k + 1) m1 cnt tb nxt bt SV ofs0 wk0 R1 ltac:(lia) HK1 HM1 HO1 Hlo0 Hlw0 HSV ltac:(lia) Hok HC1 A17 A16)
      as (R2 & m2 & Hms2 & HK2 & HM2 & HO2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|].
    split; [exact HM2|]. split; [exact HO2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(** STE: +0x504: codes = 0 goes to +0x5f8; else (lens is not NULL) a7 = 0, the constants [STk], and s9 := codes << 32 *)
Lemma blk_STE : forall m regs,
  KC regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96) ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x504)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if codes =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x5f8)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x53c)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC2 R
   /\ (codes <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ STk R)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 7; 17; 25; 28; 29; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hlo Hs1.
  fpi_facts FPI.
  intros m regs HK H16. pose proof HK as HK'. kcb_destr HK. pose proof HS as (HS0 & HS1 & HS16).
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC6 20%nat [true] NoReads
        [(25, EVar 32%nat); (22, EVar 33%nat); (16, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63)] NoRegions
        [codes; S + 168 + 2 * lo; F + 96; S + 808] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x504)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC6 20%nat [false; false] NoReads
        [(25, EVar 32%nat); (22, EVar 33%nat); (16, EVar 34%nat); (21, EVar 35%nat)]
        [(32%nat, 2^9); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63)] NoRegions
        [codes; S + 168 + 2 * lo; F + 96; S + 808] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x504)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STE-LEFT" G end.
  all: exists R; split; [exact Hms|].
  - split; [eapply (KCb_frame25 _ _ _ _ _ codes); [ | exact HK' | exact Hfr | rewrite (Hfr 25%bv eq_refl), K25; f_equal; lia]; reflexivity|].
    split; [intros Hc; lia|]. fr_weak Hfr.
  - split; [eapply (KCb_frame25 _ _ _ _ _ codes); [ | exact HK' | exact Hfr | rg HR (25%bv : reg)]; reflexivity|].
    split; [intros _; split; [rg HR (17%bv : reg)|]; unfold STk;
            split; [symex_reg HR (5%bv : reg) as A5; rewrite A5; apply zw_not_both|];
            split; [symex_reg HR (6%bv : reg) as A6; rewrite A6;
                    replace (S + 168 + 2 * lo) with (S + 2 * (84 + lo)) by lia;
                    rewrite (mod2_of_mod16_both _ _ HS16); reflexivity|];
            split; [symex_reg HR (7%bv : reg) as A7; rewrite A7; apply zw_not_both|];
            split; [rg HR (28%bv : reg)|];
            split; [rg HR (29%bv : reg)|];
            symex_reg HR (30%bv : reg) as A30; rewrite A30;
            replace (0 <? S + 808) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity|].
    fr_weak Hfr.
Qed.

(** the sort phase: +0x504 -> +0x5f8, work = itm_work lens lo codes (itm_offs count) work0 *)
Lemma sort_phase : forall m cnt wk0 tb nxt bt SV regs,
  KC regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 96) -> IM m cnt wk0 tb nxt bt SV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.OFSM F m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_offs cnt) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_1.SVin SV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len wk0 = 288 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.it_sort_ok lens lo codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_offs cnt) 288 = true ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x504)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x5f8)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC2 R /\ IM m' cnt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_work lens lo codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_offs cnt) wk0) tb nxt bt SV
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 7; 10; 11; 17; 25; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS Hblens HdFs HdSF HdSs Hl15 Hlo Hpb Hs1.
  fpi_facts FPI.
  intros m cnt wk0 tb nxt bt SV regs HK H16 HM HO HSV Hlw0 Hok.
  destruct (blk_STE m regs HK H16) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  rewrite itm_work_eq.
  destruct (Z.eqb_spec codes 0) as [E0|E0].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [rewrite itm_sort_k_0 by lia; exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (Aregs E0) as (A17 & HC1).
    assert (A16 : getr R1 16 = zw (F + 96)) by (rewrite (Hfr1 16%bv eq_refl); exact H16).
    assert (Hlo0 : arr_len (itm_offs cnt) = 16) by (rewrite itm_offs_eq; apply itm_offs_k_len).
    rewrite it_sort_ok_eq in Hok.
    destruct (st_loop (Z.to_nat (codes - 0)) 0 m cnt tb nxt bt SV (itm_offs cnt) wk0 R1 eq_refl HK1
                ltac:(rewrite itm_sort_k_0 by lia; exact HM) ltac:(rewrite itm_sort_k_0 by lia; exact HO)
                Hlo0 Hlw0 HSV ltac:(lia) Hok HC1 A17 A16)
      as (R2 & m2 & Hms2 & HK2 & HM2 & _ & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
