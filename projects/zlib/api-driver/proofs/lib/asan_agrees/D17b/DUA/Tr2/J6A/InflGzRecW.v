(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ASan inflate(), H2 (              ,           ): the record stores of OS / TIME / FLAGS (head = H <> 0), walks:
   - ios_t1: OS at +0x670, head->xflags := hold & 0xff (H + 16), head->os := hold >> 8 (H + 20), to +0x6c8;
   - itm_t1: TIME at +0x838, head->time := hold (H + 8), to +0x86c;
   - ifl_t1: FLAGS at +0x2120, head->text := bit 8 of hold (H + 0), to +0x2158.
   zlib 1.4 (                  , against mmap-port's t1/mg-asan14-inflate.dis and       's 1.4 InflGzOsA1 / TmA1 /
   FlA1): the three walks start at ios_X (+0x674) / itm_X (+0x82c) / ifl_O (+0x208c) and stop at ios_C (+0x6d0) /
   itm_C (+0x868) / ifl_C (+0x20cc). The head test reads frame 504 = (S + 56) >> 3 (the head cell's shadow; 1.3.1 had
   x1) through s1 = x9 = FA, the head through t2 = x7 = S + 56 (1.3.1: x31 = S + 48); SHB is s5 = x21 (1.3.1: x25),
   hold is s4 = x20 (1.3.1: x26). TIME and FLAGS load frame 384 = S + 16 (a3 = x13, a4 = x14) before the head test,
   as       's itm_t0 / ifl_t0, and say so in their posts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzTmA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzFlA1.
Import ListNotations.
Local Open Scope Z_scope.
(*            the zify flag line is #[local] (           , class A: new ports #[local] from the start). *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               speed fix (proof only;      step 3 text-local,     ): LiaFastL ed.4 for every lia of this text (the ios_t1
   symexF run was 2.7 s u in b9r1). *)
(*           SPEED EDITION 2 (proof only, a SUPERSEDES of the placed         ): the ios_t1 symexF run (2.2-2.3 s u, which my
   ed.1 row called an ENGINE sentence) is not ONE engine call (the planner): open-split by            's              (    ), its
   six side assertions closed by their own sentences. Nothing outside the proofs changed (BODY SAME to be checked). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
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

Section Rec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hd hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C48 : cell s6a_segs M (S + 56) 8 hd.
  Hypothesis Hhd : 0 < hd < 2 ^ 47.
  Hypothesis Hhda : hd mod 8 = 0.
  Hypothesis AmH : LayoutA.amem_rng hd 80.
  Hypothesis ZH : shz0 s6a_segs M hd 80.
  Hypothesis DSH : S + 7176 <= hd \/ hd + 80 <= S.
  Hypothesis WH : forall y : word, hd <= bv_unsigned y < hd + 80 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpH : rng RNG hd 80.
  Hypothesis FpHs : rng RNG (hd / 2 ^ 3 + 2147450880) 10.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmH as AmH';
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite shadow_of_div in R48; unfold SHB in R48;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

  (** +0x674 with head = hd: frame 504, the head cell's shadow, the head, the two stores' shadows, to +0x6d0 *)
  Lemma ios_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ios_X) M s6a_rom)
                 (mkst R' (zw ios_C) (wbytes (wbytes M (zw (hd + 16)) (Z_to_le_bytes 4 (hold mod 2 ^ 8))) (zw (hd + 20))
                                             (Z_to_le_bytes 4 (hold / 2 ^ 8))) s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    pre.
    pose proof (ia_shadow_of_range (hd + 16) ltac:(lia)) as R16. pose proof (ia_shadow_of_range (hd + 20) ltac:(lia)) as R20.
    rewrite shadow_of_div in R16, R20. unfold SHB in R16, R20.
    unfold ios_X, ios_C.
    symexF_open s6a_segs iosC_C 30%nat [true; false; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47); (36%nat, 2^64)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x674))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-OST1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-OST1" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** +0x82c with head = hd: frame 504, the head cell's shadow, the head, a3 := frame 384 = S + 16, the store's
      shadow, head->time := hold, to +0x868 *)
  Lemma itm_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_X) M s6a_rom)
                 (mkst R' (zw itm_C) (wbytes M (zw (hd + 8)) (Z_to_le_bytes 8 hold)) s6a_rom)
      /\ getr R' 13 = zw (S + 16) /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C384 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    pre.
    pose proof (ia_shadow_of_range (hd + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8. unfold SHB in R8.
    unfold itm_X, itm_C.
    symexF s6a_segs itmC_C 30%nat [true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47); (36%nat, 2^64); (37%nat, 2^48)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd; hold; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x82c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMT1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMT1" T end; fail]|].
    split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** +0x208c with head = hd: frame 504, the head cell's shadow, the head, a4 := frame 384 = S + 16, the store's
      shadow, head->text := bit 8 of hold, to +0x20cc *)
  Lemma ifl_t1 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ifl_O) M s6a_rom)
                 (mkst R' (zw ifl_C) (wbytes M (zw hd) (Z_to_le_bytes 4 (hold mod 2 ^ 9 / 2 ^ 8))) s6a_rom)
      /\ getr R' 14 = zw (S + 16) /\ (forall q, reg_in q [11; 12; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 H26 HFA HS HSa Hh AmS Zs C504 C384 C48 Hhd Hhda AmH ZH WH FpF FpS FpSs FpH FpHs.
    pre.
    pose proof (ia_shadow_of_range hd ltac:(lia)) as R0. rewrite shadow_of_div in R0. unfold SHB in R0.
    unfold ifl_O, ifl_C.
    symexF s6a_segs iflC_C 30%nat [true; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47); (36%nat, 2^64); (37%nat, 2^48)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd; hold; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x208c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FLT1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FLT1" T end; fail]|].
    split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Rec.
End FXG.
