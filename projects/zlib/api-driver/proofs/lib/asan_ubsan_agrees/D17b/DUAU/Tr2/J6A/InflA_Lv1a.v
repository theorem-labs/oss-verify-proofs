(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                  (template md5 in my delivery table), a RE-WALK. Read off the both listing
                                              RESTORE L118692 .. L118725 (+0x5640 .. +0x56c8), the totals L118726 ..
   L118759 (+0x56c8 .. +0x5750); the frame cells from                 (the CONST slots joined by value) and the both
   InflCtx6a (LMEMA's la_putc 464, la_nextc 536, la_outc 424, la_leftc 496; LVARSA: x17 = have, x23 = hold, x5 = bits).
   WHAT THE BOTH CODE DOES DIFFERENTLY (the OLD / NEW rows are in my note for this text):
   - the code points: pca_leave +0x4b5c -> +0x5640, RESTORE's end +0x4bcc -> +0x56c8, the totals' end +0x4c5c -> +0x5750;
   - left and next are FRAME CELLS at the leave (FA + 496, FA + 536), not registers; have is in a7 (x17), hold in s7
     (x23), bits in t0 (x5);
   - every frame cell moves to its both slot; the slot area is IA_SLOTS = 544 (ASan 512);
   - RESTORE also loads, between its stores, three values the totals use and one a later leg uses, and keeps them in
     registers: a2 := in (cell 344), a4 := &wrap = S + 16 (cell 400), a5 := &total_out = ZP + 40 (cell 240), a3 := S + 28
     (cell 448). So ia_lv1r has four more cell premises and four register conjuncts, and ia_lv1t takes a2 / a4 / a5 as
     register premises where the template read the cells;
   - scratch registers: RESTORE writes a0 .. a5, the totals a0, a1, a2, s4.
   The memory effects (lv_memR, lv_memT) are the template's, word for word: the same stores in the same order. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave, the first leg (+0x4c04 .. +0x4d04;             ), the
   twin of the start of           's lv_T1, in two walks (one walk over both makes SymEx2F merge the stores):
   - ia_lv1r, RESTORE (+0x4c04 .. +0x4c74), each store behind its shadow check: next_out := put (frame 280 = ZP + 24,
     put from frame 448), avail_out := left (t5), next_in := s5, avail_in := have (s8; frame 288 = ZP + 8),
     state->hold := s10 (frame 272), state->bits := s3 (frame 392);
   - ia_lv1t, the totals (+0x4c74 .. +0x4d04): total_in += (in - have) mod 2^32 (in = frame 352), total_out +=
     out - left (out = frame 376), state->total += out - left (frames 264 = ZP + 40, 304 = S + 40). It stops before
     wrap & 4 is read. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* RESTORE's end, and the totals' end (before wrap & 4 is read) *)
Definition lv1_R : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x56c8)).
Definition lv1_A : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5750)).
Definition lv1r_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [lv1_R] [].
Definition lv1t_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [lv1_A] [].

(** RESTORE's stores, in the order the code makes them *)
Definition lv_memR (M : word -> option byte) (ZP S PUT left nx have hold bits : Z) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 32)) (Z_to_le_bytes 4 left)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP) (Z_to_le_bytes 8 nx))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 8)) (Z_to_le_bytes 4 have)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 96)) (Z_to_le_bytes 8 hold)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 104)) (Z_to_le_bytes 4 bits).
(** the totals' stores *)
Definition lv_memT (M : word -> option byte) (ZP S tin' tout' tot' : Z) : word -> option byte :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 16)) (Z_to_le_bytes 8 tin')) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 40)) (Z_to_le_bytes 8 tout'))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 48)) (Z_to_le_bytes 8 tot').

Section Lv1r.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S PUT left nx have hold bits inn : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C312 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 312) 8 (ZP + 24).
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 PUT.
  Hypothesis C280 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 280) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 32)).
  Hypothesis C344 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 344) 8 inn.
  Hypothesis C400 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 400) 8 (S + 16).
  Hypothesis C240 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 240) 8 (ZP + 40).
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis C304 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 304) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ZP).
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 536) 8 nx.
  Hypothesis C288 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 288) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 8)).
  Hypothesis C448 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 448) 8 (S + 28).
  Hypothesis C392 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 392) 8 (ZP + 8).
  Hypothesis C296 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 296) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 96)).
  Hypothesis C256 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 256) 8 (S + 96).
  Hypothesis C376 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 104)).
  Hypothesis C384 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 384) 8 (S + 104).
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32;
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88;
    pose proof (shadow_of_range (ZP + 32) ltac:(lia)) as R32; pose proof (shadow_of_range ZP ltac:(lia)) as R0;
    pose proof (shadow_of_range (ZP + 8) ltac:(lia)) as R8; pose proof (shadow_of_range (S + 96) ltac:(lia)) as R80;
    pose proof (shadow_of_range (S + 104) ltac:(lia)) as R88;
    unfold SHB in R32, R0, R8, R80, R88, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S;
    unfold lv_memR, lv1_R, pca_leave.

  (** RESTORE *)
  Lemma ia_lv1r :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv1_R) (lv_memR M ZP S PUT left nx have hold bits) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (* the both image: RESTORE also loads what the totals and a later leg read: a2 = in, a4 = &wrap (S + 16),
         a5 = &total_out (ZP + 40), a3 = S + 28 *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inn
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 40)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 28)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H18 H25 H17 H23 H5 HFA HZP HS Hp Hl Hnx Hhv Hh Hb Hin DZF DSF DZS AmF AmZ AmS ZZ ZS
              C312 C464 C280 C344 C400 C240 C496 C304 C536 C288 C448 C392 C296 C256 C376 C384 WZ WS Rf Rz Rs Rzsh Rsh.
    (*     speed (             , round j7): the Section's `pre` (above) run inline, one sentence per step, word for word *)
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32.
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0.
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88.
    pose proof (shadow_of_range (ZP + 32) ltac:(lia)) as R32. pose proof (shadow_of_range ZP ltac:(lia)) as R0.
    pose proof (shadow_of_range (ZP + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (S + 96) ltac:(lia)) as R80.
    pose proof (shadow_of_range (S + 104) ltac:(lia)) as R88.
    unfold SHB in R32, R0, R8, R80, R88, H25.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z.
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S.
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S.
    unfold lv_memR, lv1_R, pca_leave.
    symex_pc_lit.
    symexF_open s6a_segs lv1r_C 40%nat [false; true; false; true; false]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
       RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat);
       RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 0); RVal (EVar 50%nat); RVal (EVar 51%nat); RVal (ELit 0); RVal (EVar 52%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (17, EVar 34%nat); (23, EVar 35%nat); (5, EVar 36%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^64); (36%nat, 64);
       (37%nat, 2^60); (38%nat, 2^63); (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^31);
       (44%nat, 2^60); (45%nat, 2^63); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^60); (50%nat, 2^60);
       (51%nat, 2^60); (52%nat, 2^60)]
      NoRegions [FA; ZP; have; hold; bits; ZP + 24; PUT; shadow_of (ZP + 32); inn; S + 16; ZP + 40; left; shadow_of ZP; nx;
                 shadow_of (ZP + 8); S + 28; ZP + 8; shadow_of (S + 96); S + 96; shadow_of (S + 104); S + 104]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x5640))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok_e. 21: sfo_sok_r. 20: sfo_sok_r. 19: sfo_sok_r. 18: sfo_sok_r. 17: sfo_sok_r. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e. 44: symex_auto. 43: symex_auto. 42: symex_auto. 41: symex_auto. 40: symex_auto. 39: symex_auto. 38: symex_auto. 37: symex_auto. 36: symex_auto. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: sfo_pins. 1: sfo_sc_e. 42: symex_auto. 41: symex_auto. 40: symex_auto. 39: symex_auto. 38: symex_auto. 37: symex_auto. 36: symex_auto. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
    all: try sh_rd.
    all: try sh_sep.
    13-17: try side.
    11-12: try side.
    9-10: try side.
    7-8: try side.
    5-6: try side.
    3-4: try side.
    2: try side.
    1: try side.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALV1R" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IALV1R" T end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv1r.

Section Lv1t.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S left have out inn tin tout tot : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw inn.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (ZP + 40).
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Ho : left <= out < 2 ^ 31.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis Htin : 0 <= tin < 2 ^ 64.
  Hypothesis Htout : 0 <= tout < 2 ^ 64.
  Hypothesis Htot : 0 <= tot < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 424) 8 out.
  Hypothesis C272 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 (S + 48).
  Hypothesis CZ16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 16) 8 tin.
  Hypothesis CZ40 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 40) 8 tout.
  Hypothesis CS40 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 48) 8 tot.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 16) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh16;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 40) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh40;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 48) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as ShS40;
    pose proof (shadow_of_range (ZP + 16) ltac:(lia)) as R16; pose proof (shadow_of_range (ZP + 40) ltac:(lia)) as R40;
    pose proof (shadow_of_range (S + 48) ltac:(lia)) as RS40;
    unfold SHB in R16, R40, RS40, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 40) AmZ AmZ ltac:(lia)) as A40Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 48) AmS AmZ ltac:(lia)) as AS40Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 48) AmS AmS ltac:(lia)) as AS40S;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A40Z; hide AS40Z; hide AS40S;
    unfold lv_memT, lv1_R, lv1_A.

  (** the totals *)
  Lemma ia_lv1t :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv1_R) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv1_A)
                        (lv_memT M ZP S (tin + (inn - have) mod 2 ^ 32) (tout + (out - left)) (tot + (out - left)))
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (* the both image: a4 = &wrap (S + 16) is RESTORE's load, kept; s4 := out - left (the out - left of the totals),
         a1 its zero extension *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (out - left)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (out - left)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 20]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H18 H25 H17 H12 H15 H14 HFA HZP HS Hl Hhv Ho Hin Htin Htout Htot DZF DSF DZS AmF AmZ AmS ZZ ZS
              C496 C424 C272 CZ16 CZ40 CS40 WZ WS Rf Rz Rs Rzsh Rsh.
    pre. symex_pc_lit.
    symexF_open s6a_segs lv1t_C 40%nat [true; true; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
       RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (17, EVar 34%nat); (12, EVar 35%nat); (15, EVar 36%nat); (14, EVar 37%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^60); (37%nat, 2^60);
       (38%nat, 2^64); (39%nat, 2^64); (40%nat, 2^31); (41%nat, 2^31); (42%nat, 2^60); (43%nat, 2^64)]
      NoRegions [FA; ZP; have; inn; ZP + 40; S + 16; tin; tout; left; out; S + 48; tot]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x56c8))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    3-4: try side.
    1-2: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALV1T" G end.
    exists R'. split; [symex_pc_lit; rewrite (Z.mod_small (out - left) (2 ^ 32)) in Hms by lia;
                      first [exact Hms | match type of Hms with ?T => idtac "HMS-IALV1T" T end; fail]|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; unfold szwrap; Z.to_euclidean_division_equations; lia]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; unfold szwrap; Z.to_euclidean_division_equations; lia]|].
    fr_done Hfr.
  Qed.
End Lv1t.
End FXG.
