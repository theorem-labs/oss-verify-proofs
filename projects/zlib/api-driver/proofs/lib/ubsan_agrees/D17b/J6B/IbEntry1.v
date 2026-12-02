(* E24b, IbEntry1 (       ): inflateBack's entry (         0x000 - 0x148): the frame and its 13 saves, the
   descriptors, strm / state checks (both non-NULL and 8-aligned under the call's context), msg = 0, mode = TYPE,
   last = 0, whave = 0, next = strm->next_in, have = next ? avail_in : 0, hold = bits = 0, left = wsize, put = window,
   the frame constants, a1 = TYPE; to the dispatch at 0x148. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import LiaFast.   (*             (    ): text-local; every Section lemma below has Proof using *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition ibE_C : cfg := CFG [] [] [] [pcb_disp] [].

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** a cell written at the top of a store chain *)
Lemma cell_ws : forall (M : word -> option byte) a b (w : nat) v' v, b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using. intros M a b w v' v -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Lemma lxor_m1 : forall a, Z.lxor a (-1) = - (a + 1).
Proof using. intros a. rewrite Z.lxor_m1_r. unfold Z.lnot. lia. Qed.

(*                        (        speed list,            ;     ; proof-only, statements unchanged): the store chain walk
   decides "is this the cell's write" by ring (a quick fail) instead of a failing lia; and the walk runs after the symex
   result hypotheses HR / Hfr / Hms are cleared (their only readers are the register conjuncts before it): Ltac profile,
   lia's zify preprocessing of every hypothesis was most of cthru's 140 s u. *)
Local Ltac lia_q := lia.
Local Ltac lia_m := lia_q.

(* down a store chain to the write of the cell (or to a premise) *)
Local Ltac cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_ws; [ring | first [reflexivity | rewrite lxor_m1; lia_q | lia_q] | lia_q | lia_q]
            | apply cell_write_other; [cthru | lia_q | lia_q | lia_q | rewrite ?length_Z_to_le_bytes; lia_q
                                      | rewrite ?length_Z_to_le_bytes; lia_q] ]
  | |- cell _ _ _ _ _ => assumption
  end.

Section Pro.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation SB := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation CP := (bc_CP v).
  Local Abbreviation sp := (bc_sp v).

  (*                        (    (3), ENGINE-QED): ib_prologue's two cases (nin = 0 / nin <> 0) as two lemmas, one
     120-step walk each, so each Qed checks one walk; ib_prologue below (statement unchanged) applies them *)
  Lemma ibp_s05_n0 : forall (M : word -> option byte) (nin av ws : Z), nin = 0 ->
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrU.f_ib_in ->
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrU.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell s6u_segs M (ZP + 56) 8 SB -> cell s6u_segs M ZP 8 nin -> (nin <> 0 -> cell s6u_segs M (ZP + 8) 4 av) ->
    cell s6u_segs M (SB + 72) 4 ws -> cell s6u_segs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps s6u_segs (mkst (bc_R0 v) (zw pcb_ib) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ getr R' 2 = zw (sp - IB_FRAME) /\ getr R' 19 = zw SB /\ getr R' 22 = zw AddrU.f_ib_in /\ getr R' 9 = zw 2
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ getr R' 8 = zw 0 /\ getr R' 25 = zw 0 /\ getr R' 10 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 24 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 11 = zw TYPE
      /\ ibframe v M' /\ cell s6u_segs M' (sp - IB_FRAME + 144) 8 nin
      /\ cell s6u_segs M' (SB + 8) 4 TYPE /\ cell s6u_segs M' (SB + 12) 4 0 /\ cell s6u_segs M' (SB + 76) 4 0
      /\ cell s6u_segs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using C.
    intros M nin av ws N0 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS' CC CWw DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS' as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CWw as (CW1 & CW2 & CW3).
    unfold IB_FRAME, mapped in *.
    assert (HS8 : SB mod 8 = 0).
    { apply Z.mod_divide; [lia|]. apply (Z.divide_trans _ 16); [exists 2; reflexivity|]. apply Z.mod_divide; [lia|exact CS3]. }
    assert (Hfr0 : 0 < sp - 256) by lia.
    unfold pcb_ib, pcb_disp. symex_pc_lit.
      subst nin.
      symex s6u_segs (CFG [] [] [] [AddrU.f_inflateBack + 0xc8] []) 120%nat [true; true; true; true; true]
        [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, ELit AddrU.f_ib_in); (12, EVar 34%nat); (13, ELit AddrU.f_ib_out);
         (14, EVar 34%nat)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 1); (37%nat, 32769);
         (38%nat, 2 ^ 63)]
        NoRegions [sp; ZP; CP; SB; 0; ws; bc_W v] NoVals F0 F0'
        (mkst (bc_R0 v) (zw (addr! (AddrU.f_inflateBack + 0))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO0" G end.
      (*             (    (2)): run 2, + 0xc8 .. pcb_disp: the frame constants (no loads, no branches) *)
      assert (B2 : getr R1 2 = zw (sp - 256)) by (symex_reg HR1 (2%bv : reg) as A; rewrite A; f_equal; lia).
      assert (B19 : getr R1 19 = zw SB) by (symex_reg HR1 (19%bv : reg) as A; rewrite A; reflexivity).
      match type of Hms1 with msteps _ _ (mkst _ _ ?mm _) =>
        assert (MF1 : forall x : word, sp - 256 <= bv_unsigned x < sp - 256 + 256 -> mm x <> None)
          by (intros x Hx; repeat apply wbytes_grows; exact (MF x Hx)) end.
      match type of Hms1 with msteps _ _ ?st1 =>
        symex s6u_segs ibE_C 40%nat NoDirs NoReads [(2, EVar 32%nat); (19, EVar 33%nat)]
          [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)] NoRegions [sp - 256; SB] NoVals F0 F0' st1 R' HR Hfr2 Hms2 end.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO0b" G end.
      exists R'. eexists. split; [symex_pc_lit; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (22%bv : reg) eq_refl); symex_reg HR1 (22%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact (Hfr1 (3%bv : reg) eq_refl)|].
      split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact (Hfr1 (4%bv : reg) eq_refl)|].
      split; [rewrite (Hfr2 (8%bv : reg) eq_refl); symex_reg HR1 (8%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (25%bv : reg) eq_refl); symex_reg HR1 (25%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (10%bv : reg) eq_refl); symex_reg HR1 (10%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (24%bv : reg) eq_refl); symex_reg HR1 (24%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (20%bv : reg) eq_refl); symex_reg HR1 (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      clear HR HR1 Hfr1 Hfr2 Hms1 Hms2.   (*              not read below *)
      split.
      { unfold ibframe, IB_FRAME. split.
        { intros r o Hin. cbn in Hin.
          (*             (    ): the 13 save slots one sentence each *)
          repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [..| contradiction].
          1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru.
          1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. }
        repeat apply conj.   (*             (    ): the 18 cell conjuncts in five sentences (the first six cells are the deep ones) *)
        1-2: first [exact I | cthru]. 1-2: first [exact I | cthru]. 1-2: first [exact I | cthru].
        1-6: first [exact I | cthru]. 1-6: first [exact I | cthru]. }   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      do 4 (split; [cthru|]). split; [cthru|].
      split.
      { intros x X1 X2 X3 X4. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia_m; reflexivity. }
      intros x Hx. repeat apply wbytes_grows. exact Hx.
  Qed.

  Lemma ibp_s05_n1 : forall (M : word -> option byte) (nin av ws : Z), nin <> 0 ->
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrU.f_ib_in ->
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrU.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell s6u_segs M (ZP + 56) 8 SB -> cell s6u_segs M ZP 8 nin -> (nin <> 0 -> cell s6u_segs M (ZP + 8) 4 av) ->
    cell s6u_segs M (SB + 72) 4 ws -> cell s6u_segs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps s6u_segs (mkst (bc_R0 v) (zw pcb_ib) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ getr R' 2 = zw (sp - IB_FRAME) /\ getr R' 19 = zw SB /\ getr R' 22 = zw AddrU.f_ib_in /\ getr R' 9 = zw 2
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ getr R' 8 = zw 0 /\ getr R' 25 = zw 0 /\ getr R' 10 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 24 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 11 = zw TYPE
      /\ ibframe v M' /\ cell s6u_segs M' (sp - IB_FRAME + 144) 8 nin
      /\ cell s6u_segs M' (SB + 8) 4 TYPE /\ cell s6u_segs M' (SB + 12) 4 0 /\ cell s6u_segs M' (SB + 76) 4 0
      /\ cell s6u_segs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using C.
    intros M nin av ws N1 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS.
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS' CC CWw DfZ DfS _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS' as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CWw as (CW1 & CW2 & CW3).
    unfold IB_FRAME, mapped in *.
    assert (HS8 : SB mod 8 = 0).
    { apply Z.mod_divide; [lia|]. apply (Z.divide_trans _ 16); [exists 2; reflexivity|]. apply Z.mod_divide; [lia|exact CS3]. }
    assert (Hfr0 : 0 < sp - 256) by lia.
    unfold pcb_ib, pcb_disp. symex_pc_lit.
      pose proof (CA N1) as CAv.
      symex s6u_segs (CFG [] [] [] [AddrU.f_inflateBack + 0xc8] []) 120%nat [true; true; true; true; false]
        [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, ELit AddrU.f_ib_in); (12, EVar 34%nat); (13, ELit AddrU.f_ib_out);
         (14, EVar 34%nat)]
        [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
         (38%nat, 32769); (39%nat, 2 ^ 63)]
        NoRegions [sp; ZP; CP; SB; nin; av; ws; bc_W v] NoVals F0 F0'
        (mkst (bc_R0 v) (zw (addr! (AddrU.f_inflateBack + 0))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO1" G end.
      (*             (    (2)): run 2, + 0xc8 .. pcb_disp: the frame constants (no loads, no branches) *)
      assert (B2 : getr R1 2 = zw (sp - 256)) by (symex_reg HR1 (2%bv : reg) as A; rewrite A; f_equal; lia).
      assert (B19 : getr R1 19 = zw SB) by (symex_reg HR1 (19%bv : reg) as A; rewrite A; reflexivity).
      match type of Hms1 with msteps _ _ (mkst _ _ ?mm _) =>
        assert (MF1 : forall x : word, sp - 256 <= bv_unsigned x < sp - 256 + 256 -> mm x <> None)
          by (intros x Hx; repeat apply wbytes_grows; exact (MF x Hx)) end.
      match type of Hms1 with msteps _ _ ?st1 =>
        symex s6u_segs ibE_C 40%nat NoDirs NoReads [(2, EVar 32%nat); (19, EVar 33%nat)]
          [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)] NoRegions [sp - 256; SB] NoVals F0 F0' st1 R' HR Hfr2 Hms2 end.
      all: try side.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRO1b" G end.
      exists R'. eexists. split; [symex_pc_lit; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (22%bv : reg) eq_refl); symex_reg HR1 (22%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (9%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (3%bv : reg) eq_refl); exact (Hfr1 (3%bv : reg) eq_refl)|].
      split; [rewrite (Hfr2 (4%bv : reg) eq_refl); exact (Hfr1 (4%bv : reg) eq_refl)|].
      split; [rewrite (Hfr2 (8%bv : reg) eq_refl); symex_reg HR1 (8%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (25%bv : reg) eq_refl); symex_reg HR1 (25%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (10%bv : reg) eq_refl); symex_reg HR1 (10%bv : reg) as A; rewrite A; rewrite (proj2 (Z.eqb_neq _ _) N1);
              rewrite ?szwrap64_32_small, ?szwrap32_small by lia; first [reflexivity | f_equal; lia]|].
      split; [rewrite (Hfr2 (24%bv : reg) eq_refl); symex_reg HR1 (24%bv : reg) as A; rewrite A; reflexivity|].
      split; [rewrite (Hfr2 (20%bv : reg) eq_refl); symex_reg HR1 (20%bv : reg) as A; rewrite A; reflexivity|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
      clear HR HR1 Hfr1 Hfr2 Hms1 Hms2.   (*              not read below *)
      split.
      { unfold ibframe, IB_FRAME. split.
        { intros r o Hin. cbn in Hin.
          (*             (    ): the 13 save slots one sentence each *)
          repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [..| contradiction].
          1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru.
          1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. 1: cthru. }
        repeat apply conj.   (*             (    ): the 18 cell conjuncts in five sentences (the first six cells are the deep ones) *)
        1-2: first [exact I | cthru]. 1-2: first [exact I | cthru]. 1-2: first [exact I | cthru].
        1-6: first [exact I | cthru]. 1-6: first [exact I | cthru]. }   (*                    ibframe's FR + 0 conjunct is True at 1.4 *)
      do 4 (split; [cthru|]). split; [cthru|].
      split.
      { intros x X1 X2 X3 X4. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia_m; reflexivity. }
      intros x Hx. repeat apply wbytes_grows. exact Hx.
  Qed.

  Lemma ib_prologue : forall (M : word -> option byte) (nin av ws : Z),
    getr (bc_R0 v) 2 = zw sp -> getr (bc_R0 v) 10 = zw ZP -> getr (bc_R0 v) 11 = zw AddrU.f_ib_in ->
    getr (bc_R0 v) 12 = zw CP -> getr (bc_R0 v) 13 = zw AddrU.f_ib_out -> getr (bc_R0 v) 14 = zw CP ->
    0 <= nin < 2 ^ 63 -> 0 <= av < 2 ^ 31 -> 0 < ws <= 32768 ->
    cell s6u_segs M (ZP + 56) 8 SB -> cell s6u_segs M ZP 8 nin -> (nin <> 0 -> cell s6u_segs M (ZP + 8) 4 av) ->
    cell s6u_segs M (SB + 72) 4 ws -> cell s6u_segs M (SB + 88) 8 (bc_W v) ->
    mapped M (sp - IB_FRAME) IB_FRAME -> mapped M ZP 112 -> mapped M SB 7176 ->
    exists R' M', msteps s6u_segs (mkst (bc_R0 v) (zw pcb_ib) M s6u_rom) (mkst R' (zw pcb_disp) M' s6u_rom)
      /\ getr R' 2 = zw (sp - IB_FRAME) /\ getr R' 19 = zw SB /\ getr R' 22 = zw AddrU.f_ib_in /\ getr R' 9 = zw 2
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ getr R' 8 = zw 0 /\ getr R' 25 = zw 0 /\ getr R' 10 = zw (if nin =? 0 then 0 else av)
      /\ getr R' 24 = zw (bc_W v) /\ getr R' 20 = zw ws /\ getr R' 11 = zw TYPE
      /\ ibframe v M' /\ cell s6u_segs M' (sp - IB_FRAME + 144) 8 nin
      /\ cell s6u_segs M' (SB + 8) 4 TYPE /\ cell s6u_segs M' (SB + 12) 4 0 /\ cell s6u_segs M' (SB + 76) 4 0
      /\ cell s6u_segs M' (ZP + 48) 8 0
      /\ (forall x : word, ~ (sp - IB_FRAME <= bv_unsigned x < sp) -> ~ (ZP + 48 <= bv_unsigned x < ZP + 56) ->
            ~ (SB + 8 <= bv_unsigned x < SB + 16) -> ~ (SB + 76 <= bv_unsigned x < SB + 80) -> M' x = M x)
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using C.
    intros M nin av ws H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS.
    destruct (Z.eq_dec nin 0) as [N0 | N1];
      [ exact (ibp_s05_n0 M nin av ws N0 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS)
      | exact (ibp_s05_n1 M nin av ws N1 H2 H10 H11 H12 H13 H14 Hnin Hav Hws CS CN CA CWS CW MF MZ MS) ].
  Qed.
End Pro.
End FXG.
