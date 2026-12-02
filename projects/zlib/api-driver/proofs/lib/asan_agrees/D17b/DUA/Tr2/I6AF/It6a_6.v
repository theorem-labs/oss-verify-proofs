(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's sort (            +0x4c4 .. +0x57c): for each symbol with a
   non-zero length l, work[offs[l]++] = sym. Three shadow checks per such symbol, all shz0 (lens and work in the state
   block, offs in the frame). The model: ItableModel.itm_sort_k; the work index stays below 288 by the model's
   it_sort_ok (it_safe_sort), which the loop takes as a premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_5.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC6 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x4f4)); (addr! (AddrA.f_inflate_table + 0x57c))] [].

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
(*     (         ): guards tries keep_arith first (lia / mlia over the Z-arithmetic facts only); the original
   whole-context tactics follow as before, so a goal either closes as before or is left as before (was 1.9 s for one
   `all: guards.` sweep) *)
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
Proof.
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

(** STT: one symbol of the sort at +0x4f4 (a0 = t1 = &lens[lo + k], a7 = k, t0 = codes, a6 = &offs[0]) *)
Lemma blk_STT : forall k m cnt wk tb nxt bt SV ofs regs,
  KC2 regs -> IM m cnt wk tb nxt bt SV -> OFSM F m ofs -> 0 <= k < codes ->
  getr regs 10 = zw (S + 168 + (lo + k) * 2) -> getr regs 6 = zw (S + 168 + (lo + k) * 2) ->
  getr regs 17 = zw k -> getr regs 5 = zw codes -> getr regs 16 = zw (F + 96) ->
  (arr_get lens (lo + k) <> 0 -> 0 <= arr_get ofs (arr_get lens (lo + k)) < 288) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom)
                 (mkst R (if codes =? k + 1 then ((waddr! (AddrA.f_inflate_table + 0x57c)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word)) m' s6a_rom)
   /\ m' = (if arr_get lens (lo + k) =? 0 then m
            else wbytes (wbytes m (zw (F + 96 + 2 * arr_get lens (lo + k)))
                                  (Z_to_le_bytes 2 (arr_get ofs (arr_get lens (lo + k)) + 1)))
                        (zw (S + 808 + 2 * arr_get ofs (arr_get lens (lo + k)))) (Z_to_le_bytes 2 k))
   /\ KC2 R /\ getr R 10 = zw (S + 168 + (lo + (k + 1)) * 2) /\ getr R 6 = zw (S + 168 + (lo + (k + 1)) * 2)
   /\ getr R 17 = zw (k + 1) /\ getr R 5 = zw codes /\ getr R 16 = zw (F + 96)
   /\ (forall r, reg_in r [6; 7; 10; 11; 17; 28]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros k m cnt wk tb nxt bt SV ofs regs HK HM HO Hk H10 H6 H17 H5 H16 Hob.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  destruct HO as (Hoc & Hobd).
  set (l := arr_get lens (lo + k)) in *.
  assert (Hl : 0 <= l <= 15) by (subst l; pose proof (Hblens (lo + k) ltac:(lia)); pose proof (Hl15 k ltac:(lia)); lia).
  pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec l 0) as [El|El].
  - destruct (Z.eqb_spec codes (k + 1)) as [Ec|Ec].
    1: symF_open s6a_segs itC6 20%nat [false; true; true] [RVal (ELit 0); RVal (EVar 36%nat)]
          [(10, EVar 32%nat); (6, EVar 32%nat); (17, EVar 33%nat); (5, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16)] NoRegions
          [S + 168 + (lo + k) * 2; k; codes; F + 96; l] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom) R HR Hfr Hms.
    8: symF_open s6a_segs itC6 20%nat [false; true; false] [RVal (ELit 0); RVal (EVar 36%nat)]
          [(10, EVar 32%nat); (6, EVar 32%nat); (17, EVar 33%nat); (5, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16)] NoRegions
          [S + 168 + (lo + k) * 2; k; codes; F + 96; l] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom) R HR Hfr Hms.
    (*     (         ): the two runs opened (run 1 = goals 1-7, run 2 = goals 8-14); each side assertion one sentence, last goal first *)
    13: symF_ob_acc.
    12: symF_ob_sok.
    11: symF_ob_fb.
    10: symF_ob_vb.
    9: symF_ob_pins.
    8: symF_ob_sc.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try side. all: try sh_rd. all: try symex_read_auto. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-0" G end.
    all: exists R, m; split; [exact Hms|]; split; [reflexivity|].
    all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: split; [rg HR (10%bv : reg)|]. all: split; [rg HR (6%bv : reg)|]. all: split; [rg HR (17%bv : reg)|].
    all: split; [rg HR (5%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
  - specialize (Hob El). pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_amF _ _ _ _ _ _ _ _ B) as AmF.
    destruct (Z.eqb_spec codes (k + 1)) as [Ec|Ec].
    1: symF_open s6a_segs itC6 30%nat [false; false; false; true; true]
          [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0)]
          [(10, EVar 32%nat); (6, EVar 32%nat); (17, EVar 33%nat); (5, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (21, EVar 38%nat)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 288); (38%nat, 2^63)] NoRegions
          [S + 168 + (lo + k) * 2; k; codes; F + 96; l; arr_get ofs l; S + 808] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom) R HR Hfr Hms.
    8: symF_open s6a_segs itC6 30%nat [false; false; false; true; false]
          [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0)]
          [(10, EVar 32%nat); (6, EVar 32%nat); (17, EVar 33%nat); (5, EVar 34%nat); (16, EVar 35%nat); (20, ELit 2147450880);
           (21, EVar 38%nat)]
          [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^9); (35%nat, 2^63); (36%nat, 16); (37%nat, 288); (38%nat, 2^63)] NoRegions
          [S + 168 + (lo + k) * 2; k; codes; F + 96; l; arr_get ofs l; S + 808] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom) R HR Hfr Hms.
    (*     (         ): the two runs opened (run 1 = goals 1-7, run 2 = goals 8-14); each side assertion one sentence, last goal first *)
    13: symF_ob_acc.
    12: symF_ob_sok.
    11: symF_ob_fb.
    10: symF_ob_vb.
    9: symF_ob_pins.
    8: symF_ob_sc.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try side. all: try sh_rd. all: try sh_sep. all: try ofs_rd Hoc Hobd. all: try symex_read_auto. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STT-LEFT-1" G end.
    all: exists R; eexists; split; [exact Hms|].
    all: split; [f_equal; [f_equal; f_equal; lia | f_equal; lia]|].
    all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: split; [rg HR (10%bv : reg)|]. all: split; [rg HR (6%bv : reg)|]. all: split; [rg HR (17%bv : reg)|].
    all: split; [rg HR (5%bv : reg)|]. all: split; [rg HR (16%bv : reg)|]. all: fr_weak Hfr.
Qed.

(** the sort loop: from symbol k to codes; (offs, work) follow itm_sort_k *)
Lemma st_loop : forall n k m cnt tb nxt bt SV ofs0 wk0 regs,
  n = Z.to_nat (codes - k) ->
  KC2 regs -> IM m cnt (snd (itm_sort_k lens lo k ofs0 wk0)) tb nxt bt SV ->
  OFSM F m (fst (itm_sort_k lens lo k ofs0 wk0)) -> arr_len ofs0 = 16 -> arr_len wk0 = 288 -> SVin SV ->
  0 <= k < codes ->
  snd (itm_sort_ok_k lens lo codes ofs0 288) = true ->
  getr regs 10 = zw (S + 168 + (lo + k) * 2) -> getr regs 6 = zw (S + 168 + (lo + k) * 2) ->
  getr regs 17 = zw k -> getr regs 5 = zw codes -> getr regs 16 = zw (F + 96) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m' s6a_rom)
   /\ KC2 R /\ IM m' cnt (snd (itm_sort_k lens lo codes ofs0 wk0)) tb nxt bt SV
   /\ OFSM F m' (fst (itm_sort_k lens lo codes ofs0 wk0))
   /\ (forall r, reg_in r [6; 7; 10; 11; 17; 28]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction n as [|n IH]; intros k m cnt tb nxt bt SV ofs0 wk0 regs En HK HM HO Hlo0 Hlw0 HSV Hk Hok H10 H6 H17 H5 H16;
    [lia|].
  pose proof (itm_sort_ok_k_inv lens lo ofs0 wk0 288 k ltac:(lia)
                (itm_sort_ok_k_le lens lo ofs0 288 codes (k + 1) ltac:(lia) Hok)) as (_ & Hob).
  destruct (itm_sort_k_len lens lo k ofs0 wk0) as (Lo & Lw).
  destruct (blk_STT k m cnt (snd (itm_sort_k lens lo k ofs0 wk0)) tb nxt bt SV (fst (itm_sort_k lens lo k ofs0 wk0)) regs
              HK HM HO Hk H10 H6 H17 H5 H16 Hob)
    as (R1 & m1 & Hms1 & Em1 & HK1 & A10 & A6 & A17 & A5 & A16 & Hfr1).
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
  - destruct (IH (k + 1) m1 cnt tb nxt bt SV ofs0 wk0 R1 ltac:(lia) HK1 HM1 HO1 Hlo0 Hlw0 HSV ltac:(lia) Hok A10 A6 A17 A5 A16)
      as (R2 & m2 & Hms2 & HK2 & HM2 & HO2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|].
    split; [exact HM2|]. split; [exact HO2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(** STE: +0x4c4: codes = 0 goes to +0x57c; else a7 = 0, t0 = codes, a0 = t1 = &lens[lo], and s9 := codes << 32 *)
Lemma blk_STE : forall m regs,
  KC regs ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4c4)) : word) m s6a_rom)
              (mkst R (if codes =? 0 then ((waddr! (AddrA.f_inflate_table + 0x57c)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x4f4)) : word)) m s6a_rom)
   /\ KC2 R
   /\ (codes <> 0 -> getr R 10 = zw (S + 168 + (lo + 0) * 2) /\ getr R 6 = zw (S + 168 + (lo + 0) * 2)
                     /\ getr R 17 = zw 0 /\ getr R 5 = zw codes)
   /\ (forall r, reg_in r [5; 6; 10; 17; 25]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m regs HK. pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC6 10%nat [true] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4c4)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC6 10%nat [false] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4c4)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "STE-LEFT" G end.
  all: exists R; split; [exact Hms|].
  - split; [eapply (KCb_frame25 _ _ _ _ _ codes); [ | exact HK' | exact Hfr | rewrite (Hfr 25%bv eq_refl), K25; f_equal; lia]; reflexivity|].
    split; [intros Hc; lia|]. fr_weak Hfr.
  - split; [eapply (KCb_frame25 _ _ _ _ _ codes); [ | exact HK' | exact Hfr | rg HR (25%bv : reg)]; reflexivity|].
    split; [intros _; split; [rg HR (10%bv : reg)|]; split; [rg HR (6%bv : reg)|]; split; [rg HR (17%bv : reg) | rg HR (5%bv : reg)]|].
    fr_weak Hfr.
Qed.

(** the sort phase: +0x4c4 -> +0x57c, work = itm_work lens lo codes (itm_offs count) work0 *)
Lemma sort_phase : forall m cnt wk0 tb nxt bt SV regs,
  KC regs -> getr regs 16 = zw (F + 96) -> IM m cnt wk0 tb nxt bt SV -> OFSM F m (itm_offs cnt) -> SVin SV ->
  arr_len wk0 = 288 -> it_sort_ok lens lo codes (itm_offs cnt) 288 = true ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x4c4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m' s6a_rom)
   /\ KC2 R /\ IM m' cnt (itm_work lens lo codes (itm_offs cnt) wk0) tb nxt bt SV
   /\ (forall r, reg_in r [5; 6; 7; 10; 11; 17; 25; 28]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m cnt wk0 tb nxt bt SV regs HK H16 HM HO HSV Hlw0 Hok.
  destruct (blk_STE m regs HK) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  rewrite itm_work_eq.
  destruct (Z.eqb_spec codes 0) as [E0|E0].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [rewrite itm_sort_k_0 by lia; exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (Aregs E0) as (A10 & A6 & A17 & A5).
    assert (A16 : getr R1 16 = zw (F + 96)) by (rewrite (Hfr1 16%bv eq_refl); exact H16).
    assert (Hlo0 : arr_len (itm_offs cnt) = 16) by (rewrite itm_offs_eq; apply itm_offs_k_len).
    rewrite it_sort_ok_eq in Hok.
    destruct (st_loop (Z.to_nat (codes - 0)) 0 m cnt tb nxt bt SV (itm_offs cnt) wk0 R1 eq_refl HK1
                ltac:(rewrite itm_sort_k_0 by lia; exact HM) ltac:(rewrite itm_sort_k_0 by lia; exact HO)
                Hlo0 Hlw0 HSV ltac:(lia) Hok A10 A6 A17 A5 A16)
      as (R2 & m2 & Hms2 & HK2 & HM2 & _ & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
