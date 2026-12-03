(* inflate(), inf_leave: the updatewindow decision. When wsize <> 0, or out <> left and mode < BAD and
   (flush <> Z_FINISH or mode < CHECK), the code calls updatewindow(strm, strm->next_out, out - left) from inflate+0x593c
   (it returns to inflate+0x5968); otherwise it goes on to the skip target inflate+0x59c4. Six lemmas, one per path.
   Registers and frame cells: &wsize = S + 72 is in a0; flush is in s3; left is the frame cell FA + 496 and out the cell
   FA + 424; the call path saves have (a7) in s5, so after the call path x21 holds have, not the shadow base; next_out's
   shadow address is the frame cell FA + 416. Scratch registers: the skips a0, a1; the calls ra, a0, a1, a2, s5.
   No UBSan check on these paths.
   Proof layout: each `call_run` / `skip_run` use is written out as sentences: the walk by an open split of symexF (a
   text-local symexF_open, the six side assertions as their own sentences, last goal first; at the three largest walks
   the access assertion one load / store per sentence), the macro's `try` closers one `all:` sentence each, then its
   post. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv4a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* Text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are left open (first
   branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins.
   1: sfo_sc.` (the branch tactics word for word); `sfo_acc_e` is `sfo_acc` without its last step, so its goals (one
   per load / store) can be closed one per sentence by `try symexF_acc`. *)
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
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].

(* updatewindow's return, and the path past the call.
   The both image, read from the listing: the decision at +0x593c reads wsize (a0 = &wsize), then for wsize = 0 left
   and out from the frame cells 496 / 424 (beq out, left), mode in a2 (          ), flush in s3 (bne 4), mode again
   (          ); the call path +0x5944 checks next_out's shadow (frame 416), s5 := have (a7), a2 := s4 (= out - left),
   `jal` updatewindow (ra = +0x5968). The skip target is +0x59c4. *)
Definition lv5_RU : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x5968)).
Definition lv5_S : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x59c4)).
Definition lv5U_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow] [].
Definition lv5S_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [lv5_S] [].

Section Lv5.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S PUT left out ws mode flush have : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H18 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  (* the both image: a0 (x10) = &wsize, a2 (x12) = mode, s3 (x19) = flush (InflA_Lv4a.ia_lv4_dt); s4 (x20) = out - left
     from the totals (InflA_Lv1a.ia_lv1t); a7 (x17) = have; left and out are read from the frame cells 496 / 424 *)
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 72).
  Hypothesis H12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mode.
  Hypothesis H19 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (out - left).
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : left <= out < 2 ^ 31.
  Hypothesis Hws : 0 <= ws < 2 ^ 31.
  Hypothesis Hm : 0 <= mode < 2 ^ 31.
  Hypothesis Hf : 0 <= flush < 2 ^ 31.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis AmZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112.
  Hypothesis CWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 72) 4 ws.
  Hypothesis C416 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 416) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ZP + 24)).
  Hypothesis C424 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 424) 8 out.
  Hypothesis C496 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 496) 8 left.
  Hypothesis CZ24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (ZP + 24) 8 PUT.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SLOTS.
  Hypothesis Rz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rzsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shz0_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (ZP + 24) ltac:(lia)) as R24; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R24, H25;
    let hide H := (let T := type of H in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd T) in H) in hide DZF; hide DSF; hide DZS;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D, lv5_RU, lv5_S.

  (* the call's post. The both image: s5 (x21) = have (the template's call kept left in s3) *)
  Definition lv5_call_post (R' : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv5_RU /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (out - left)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 21]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).

  Local Ltac call_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs lv5U_C 40%nat brs rds
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
       (12, EVar 42%nat); (19, EVar 41%nat); (17, EVar 43%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31); (43%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode; have]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try side;
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end);
    lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5CALL" G end;
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5CALL" T end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|];
    fr_done Hfr.

  Local Ltac skip_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs lv5S_C 40%nat brs rds
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
       (12, EVar 42%nat); (19, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms;
    try side;
    lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5SKIP" G end;
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5SKIP" T end; fail]|];
    fr_done Hfr.

  Lemma ia_lv5_callw : ws <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H10 H12 H19 H26 H17 HFA HZP HS Hp Hl Ho Hws Hm Hf Hhv DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0. pre. unfold lv5_call_post. symex_pc_lit.
    symexF_open s6a_segs lv5U_C 40%nat [false; true] [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (17, EVar 43%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31); (43%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode; have]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5CALL" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5CALL" T end; fail]|]; split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|]; fr_done Hfr).
  Qed.

  Lemma ia_lv5_skipo : ws = 0 -> out = left ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv5_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H18 H25 H10 H12 H19 H26 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL. clear Hhv. pre. symex_pc_lit.
    symexF_open s6a_segs lv5S_C 40%nat [true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5SKIP" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5SKIP" T end; fail]|]; fr_done Hfr).
  Qed.

  Lemma ia_lv5_skipm : ws = 0 -> out <> left -> 16208 < mode ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv5_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H18 H25 H10 H12 H19 H26 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB. clear Hhv. pre. symex_pc_lit.
    symexF_open s6a_segs lv5S_C 40%nat [true; false; true] [RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5SKIP" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5SKIP" T end; fail]|]; fr_done Hfr).
  Qed.

  Lemma ia_lv5_callf : ws = 0 -> out <> left -> mode <= 16208 -> flush <> 4 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H10 H12 H19 H26 H17 HFA HZP HS Hp Hl Ho Hws Hm Hf Hhv DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. pre. unfold lv5_call_post. symex_pc_lit.
    symexF_open s6a_segs lv5U_C 40%nat [true; false; false; true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (17, EVar 43%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31); (43%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode; have]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5CALL" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5CALL" T end; fail]|]; split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|]; fr_done Hfr).
  Qed.

  Lemma ia_lv5_callm : ws = 0 -> out <> left -> mode <= 16205 -> flush = 4 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H10 H12 H19 H26 H17 HFA HZP HS Hp Hl Ho Hws Hm Hf Hhv DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. pre. unfold lv5_call_post. symex_pc_lit.
    symexF_open s6a_segs lv5U_C 40%nat [true; false; false; false; true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (17, EVar 43%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31); (43%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode; have]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5CALL" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5CALL" T end; fail]|]; split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|]; split; [let A := fresh "A" in symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|]; fr_done Hfr).
  Qed.

  Lemma ia_lv5_skipc : ws = 0 -> out <> left -> 16205 < mode <= 16208 -> flush = 4 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv5_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using H9 H18 H25 H10 H12 H19 H26 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C416
              C424 C496 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. clear Hhv. pre. symex_pc_lit.
    symexF_open s6a_segs lv5S_C 40%nat [true; false; false; false; false] [RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (10, EVar 34%nat); (20, EVar 37%nat);
      (12, EVar 42%nat); (19, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
      (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflate + 0x593c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5SKIP" G end; exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5SKIP" T end; fail]|]; fr_done Hfr).
  Qed.
End Lv5.
End FXG.
