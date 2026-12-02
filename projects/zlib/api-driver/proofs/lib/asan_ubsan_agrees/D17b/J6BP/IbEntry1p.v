(* ZIB_P (g-residue): the P twin of              (       ), inflateBack's entry on the plain image (          
   +0x0 .. +0x134): the 240-byte frame and its 13 saves, in_desc / out / out_desc in the frame, strm / state non-NULL
   (no alignment traps on P), msg = 0, mode = TYPE, last = 0, whave = 0, next = strm->next_in (FR + 128), have = next ?
   avail_in : 0 (s4), hold = bits = 0 (s2, s5), left = wsize (s3), put = window (s11), s7 = state + 152, s8 = 24, the
   frame constants, a0 = TYPE; to the dispatch at +0x134.  This walk is the check of IbCtx6p's ibframe and IBFIX. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p.
(*                step 3, text-local (    ): this file's lia keeps only the facts the goal depends on *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition ibE_C : cfg := CFG [] [] [] [pcb_disp] [].

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** a cell written at the top of a store chain (IbEntry1's) *)
Lemma cell_ws : forall (M : word -> option byte) a b (w : nat) v' v, b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell DPImg.psegs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v' v -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Lemma lxor_m1 : forall a, Z.lxor a (-1) = - (a + 1).
Proof. intros a. rewrite Z.lxor_m1_r. unfold Z.lnot. lia. Qed.

(*          (    , proof only): a cell's arithmetic side goal with the cell / memory facts out of lia's sight *)
Local Ltac lz := repeat match goal with
  | H : cell _ _ _ _ _ |- _ => clear H
  | H : _ -> cell _ _ _ _ _ |- _ => clear H
  | H : forall _ : word, _ |- _ => clear H
  end; lia.

(* down a store chain to the write of the cell (or to a premise).          (    ): a layer that does not write the cell is
   passed first, its five side goals checked before going deeper; only the layer that writes it takes cell_ws (the
   11-15 order tried cell_ws at every layer: 5598 lia calls, most of them failing equalities) *)
Local Ltac cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_write_other; [idtac | lz | lz | lz | rewrite ?length_Z_to_le_bytes; lz
                                      | rewrite ?length_Z_to_le_bytes; lz]; cthru
            | apply cell_ws; [lz | first [reflexivity | rewrite lxor_m1; lz | lz] | lz | lz] ]
  | |- cell _ _ _ _ _ => assumption
  end.

(*          (    , proof only, statements unchanged;                       OPEN-ASSERT SPLIT): each prologue run's one
   symex sentence (ENGINE 2.43 / 1.76 s u in z13) becomes symex_open + one sentence per side-condition assertion. The block
   below is Ifw1p's (                  l.173-258,               's copy of          's design), word for word. *)
(*      (              , G05 help:          's design for the J6B twin Ifw1,                                       ,
   copied word for word): SymEx2Tac.symex with its five side-condition assertions left OPEN as goals 1-5 (scs, pins, vb,
   fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics
   symex runs in those assert branches, word for word; a caller proves them in separate sentences, last goal first. The
   engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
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
          | assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

Section Pro.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation SB := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation sp := (bc_sp v).

  (**          (     step 4, proof only): ib_prologue's two branches (nin = 0, nin <> 0) are proved as two local lemmas;
      the one Qed was 3.4 s u. ib_prologue's statement is unchanged (below). *)
  Local Lemma ib_prologue_z : forall (M : word -> option byte) (nin av ws : Z), nin = 0 ->
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrP.f_ib_in ->
    (*                    the arguments are a0 .. a4 (ABI): out is a3 = x13 (the register carry had made it x14) *)
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrP.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell DPImg.psegs M (ZP + 56) 8 SB -> cell DPImg.psegs M ZP 8 nin -> (nin <> 0 -> cell DPImg.psegs M (ZP + 8) 4 av) ->
    cell DPImg.psegs M (SB + 72) 4 ws -> cell DPImg.psegs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps DPImg.psegs (mkst (bc_R0 v) (zw pcb_ib) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ IBFIX v R'
      /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 21 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 26 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 10 = zw TYPE
      /\ ibframe v M' /\ cell DPImg.psegs M' (sp - IB_FRAME + 128) 8 nin
      /\ cell DPImg.psegs M' (SB + 8) 4 TYPE /\ cell DPImg.psegs M' (SB + 12) 4 0 /\ cell DPImg.psegs M' (SB + 76) 4 0
      /\ cell DPImg.psegs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof.
    intros M nin av ws N0 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS' CC CWw DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS' as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CWw as (CW1 & CW2 & CW3).
    unfold IB_FRAME, mapped in *.
    assert (Hfr0 : 0 < sp - 240) by lia.
    unfold pcb_ib, pcb_disp. symex_pc_lit.
      subst nin.
      symex_open DPImg.psegs ibE_C 120%nat [false; false; true]   (*           was symex *)
        [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, ELit AddrP.f_ib_in); (12, EVar 34%nat); (13, ELit AddrP.f_ib_out);
         (14, EVar 34%nat)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 1); (37%nat, 32769);
         (38%nat, 2 ^ 63)]
        NoRegions [sp; ZP; CP; SB; 0; ws; bc_W v] NoVals F0 F0'
        (mkst (bc_R0 v) (zw (addr! (AddrP.f_inflateBack + 0))) M s6p_rom) R' HR Hfr Hms.
      (*          (    , as Ifw1p): symex's five assertions, each in its own sentence, last goal first *)
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO0" G end.
      exists R'. eexists. split; [symex_pc_lit; exact Hms|].
      split.
      { unfold IBFIX, IB_FRAME.
        split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
        split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
        split; [exact (Hfr (3%bv : reg) eq_refl) | exact (Hfr (4%bv : reg) eq_refl)]. }
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      (*          (    , proof only): the symbolic run's facts are not read below; out of every later lia's context *)
      clear Hms HR Hfr.
      split.
      { unfold ibframe, IB_FRAME. split.
        { intros r o Hin. cbn in Hin.
          (*          (    ): one sentence per saved slot (13 = length ib_saved) *)
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          contradiction. }
        (*          (    ): one sentence per frame cell (ibframe's 15 conjuncts after the saved registers) *)
        repeat apply conj.
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru]. }
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|].
      split.
      { intros x X1 X2 X3 X4. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
      intros x Hx. repeat apply wbytes_grows. exact Hx.
  Qed.

  Local Lemma ib_prologue_n : forall (M : word -> option byte) (nin av ws : Z), nin <> 0 ->
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrP.f_ib_in ->
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrP.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell DPImg.psegs M (ZP + 56) 8 SB -> cell DPImg.psegs M ZP 8 nin -> (nin <> 0 -> cell DPImg.psegs M (ZP + 8) 4 av) ->
    cell DPImg.psegs M (SB + 72) 4 ws -> cell DPImg.psegs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps DPImg.psegs (mkst (bc_R0 v) (zw pcb_ib) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ IBFIX v R'
      /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 21 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 26 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 10 = zw TYPE
      /\ ibframe v M' /\ cell DPImg.psegs M' (sp - IB_FRAME + 128) 8 nin
      /\ cell DPImg.psegs M' (SB + 8) 4 TYPE /\ cell DPImg.psegs M' (SB + 12) 4 0 /\ cell DPImg.psegs M' (SB + 76) 4 0
      /\ cell DPImg.psegs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof.
    intros M nin av ws N1 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS' CC CWw DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS' as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CWw as (CW1 & CW2 & CW3).
    unfold IB_FRAME, mapped in *.
    assert (Hfr0 : 0 < sp - 240) by lia.
    unfold pcb_ib, pcb_disp. symex_pc_lit.
      pose proof (CA N1) as CAv.
      symex_open DPImg.psegs ibE_C 120%nat [false; false; false]   (*           was symex *)
        [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, ELit AddrP.f_ib_in); (12, EVar 34%nat); (13, ELit AddrP.f_ib_out);
         (14, EVar 34%nat)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
         (38%nat, 32769); (39%nat, 2 ^ 63)]
        NoRegions [sp; ZP; CP; SB; nin; av; ws; bc_W v] NoVals F0 F0'
        (mkst (bc_R0 v) (zw (addr! (AddrP.f_inflateBack + 0))) M s6p_rom) R' HR Hfr Hms.
      (*          (    , as Ifw1p): symex's five assertions, each in its own sentence, last goal first *)
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO1" G end.
      exists R'. eexists. split; [symex_pc_lit; exact Hms|].
      split.
      { unfold IBFIX, IB_FRAME.
        split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
        split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
        split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
        split; [exact (Hfr (3%bv : reg) eq_refl) | exact (Hfr (4%bv : reg) eq_refl)]. }
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; rewrite (proj2 (Z.eqb_neq _ _) N1);
              rewrite ?szwrap64_32_small, ?szwrap32_small by lia; first [reflexivity | f_equal; lia]|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      (*          (    , proof only): the symbolic run's facts are not read below; out of every later lia's context *)
      clear Hms HR Hfr.
      split.
      { unfold ibframe, IB_FRAME. split.
        { intros r o Hin. cbn in Hin.
          (*          (    ): one sentence per saved slot (13 = length ib_saved) *)
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          destruct Hin as [Hin|Hin]; [injection Hin as <- <-; cthru|].
          contradiction. }
        (*          (    ): one sentence per frame cell (ibframe's 15 conjuncts after the saved registers) *)
        repeat apply conj.
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru].
        1: first [exact I | cthru]. 1: first [exact I | cthru]. 1: first [exact I | cthru]. }
      split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|]. split; [cthru|].
      split.
      { intros x X1 X2 X3 X4. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
      intros x Hx. repeat apply wbytes_grows. exact Hx.
  Qed.

  Lemma ib_prologue : forall (M : word -> option byte) (nin av ws : Z),
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrP.f_ib_in ->
    (*                    the arguments are a0 .. a4 (ABI): out is a3 = x13 (the register carry had made it x14) *)
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrP.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell DPImg.psegs M (ZP + 56) 8 SB -> cell DPImg.psegs M ZP 8 nin -> (nin <> 0 -> cell DPImg.psegs M (ZP + 8) 4 av) ->
    cell DPImg.psegs M (SB + 72) 4 ws -> cell DPImg.psegs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps DPImg.psegs (mkst (bc_R0 v) (zw pcb_ib) M s6p_rom) (mkst R' (zw pcb_disp) M' s6p_rom)
      /\ IBFIX v R'
      /\ getr R' 18 = zw 0 /\ getr R' 22 = zw 0 /\ getr R' 21 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 26 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 10 = zw TYPE
      /\ ibframe v M' /\ cell DPImg.psegs M' (sp - IB_FRAME + 128) 8 nin
      /\ cell DPImg.psegs M' (SB + 8) 4 TYPE /\ cell DPImg.psegs M' (SB + 12) 4 0 /\ cell DPImg.psegs M' (SB + 76) 4 0
      /\ cell DPImg.psegs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof.
    intros M nin av ws. destruct (Z.eq_dec nin 0) as [N0 | N1];
      [exact (ib_prologue_z M nin av ws N0) | exact (ib_prologue_n M nin av ws N1)].
  Qed.
End Pro.
End FXG.
