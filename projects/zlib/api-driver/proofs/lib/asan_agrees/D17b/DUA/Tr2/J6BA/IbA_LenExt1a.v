(* ZIB_A, arm group LEN (g-residue,           ): a length code's extra bits on the dsl ASan image (the head of the ASan
   twin of                's dist_arm, which on P starts after the op tests), in the footprint form:
   - lx_entry: from the op dispatch ls_E (+0x1974) with a length op (op != 0, no 32, no 64): s9 = in_desc, &extra
     (frame 32) in s3 and its shadow address in s6 (also parked in frame 176), extra := op & 15 behind the shadow check;
     extra = 0 goes to the distance code dist_S (+0x1b88); else bits >= extra goes to lx_D (+0x1b54), else to the
     NEEDBITS loop head lx_H (+0x19c0);
   - lx_add: from lx_D (a0 = extra): length's shadow checked through frame 344, length += BITS(extra), hold >>= extra,
     bits -= extra, to dist_S.
   zlib 1.4 (unit-d           , paths by                      from ls_E = + 0x1928: FFFFT / FFFFFFT / FFFFFFF;
   lx_D: F): the dispatch reloads s6 (frame 264 = ZP), a2 (frame 296 = W + put), s10 (frame 400 = in()); s3 = &extra
   (frame 40 = S + 116), a3 = its shadow address (stored to frame 344), extra := op & 15 behind the shadow check,
   s8 = &distbits (frame 120 = S + 140); extra = 0 goes to dist_S (+ 0x1b48, IbA_DistPre), bits >= extra to lx_D
   (+ 0x1b18), else to the NEEDBITS(extra) loop head lx_H (+ 0x1980). lx_add checks length's shadow byte through s4
   (x20) and keeps hold in s11 (x27). dist_S lives in IbA_DistPre since the Dist cut. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_DistPre IbA_LenFast2a IbA_LenSym2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac idx := rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.
Local Ltac bits_side :=
  lazymatch goal with
  | |- Z.land ?o 32 = 0 => assumption
  | |- Z.land ?o 64 = 0 => assumption
  | |- _ => idtac
  end.

Definition lx_D : Z := (addr! (AddrA.f_inflateBack + 0x1b18)).   (* the extra bits in hand: add them; 1.3.1: + 0x1b54 *)
Definition lx_H : Z := (addr! (AddrA.f_inflateBack + 0x1980)).   (* NEEDBITS(extra)'s loop head; 1.3.1: + 0x19c0 *)
Definition lxE_C : cfg := CFG [] [] [] [dist_S; lx_D; lx_H] [].
Definition lxS_C : cfg := CFG [] [] [] [dist_S] [].

(** the outcome of lx_entry: dist_S when extra = 0, lx_D when bits >= extra, lx_H otherwise *)
Definition lx_target (e bits : Z) : Z := if e =? 0 then dist_S else if e <=? bits then lx_D else lx_H.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW op bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw op.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HPW : 0 <= PW < 2 ^ 63.
  Hypothesis Hop : 0 < op < 256.
  Hypothesis H32 : Z.land op 32 = 0.
  Hypothesis H64 : Z.land op 64 = 0.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C264 : cell s6a_segs M (FA + 264) 8 ZP.
  Hypothesis C296 : cell s6a_segs M (FA + 296) 8 PW.
  Hypothesis C400 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis C40 : cell s6a_segs M (FA + 40) 8 (S + 116).
  Hypothesis C120 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None.
  Hypothesis W176 : forall x : word, FA + 344 <= bv_unsigned x < FA + 352 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition lx_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15))) (zw (FA + 344))
           (Z_to_le_bytes 8 ((S + 116) / 2 ^ 3 + 2147450880)).

  Lemma lx_entry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                  (mkst R' (zw (lx_target (Z.land op 15) bits)) lx_mem s6a_rom)
      /\ getr R' 22 = zw ZP /\ getr R' 12 = zw PW /\ getr R' 26 = zw AddrA.f_ib_in
      /\ getr R' 19 = zw (S + 116) /\ getr R' 24 = zw (S + 140)
      /\ getr R' 13 = zw ((S + 116) / 2 ^ 3 + 2147450880)
      /\ getr R' 10 = zw (Z.land op 15)
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 22; 24; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H18 H25 HFA HS HZ HPW Hop H32 H64 Hb DSF AmF AmS ZS C264 C296 C400 C40 C120 W100 W176 Rf Rs Rsh.
    assert (He : 0 <= Z.land op 15 <= 15).
    { replace (Z.land op 15) with (op mod 16).
      - pose proof (Z.mod_pos_bound op 16 ltac:(lia)). lia.
      - change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. }
    assert (HL15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold SHB in H25.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ls_E, lx_target, lx_mem, dist_S, lx_D, lx_H.
    destruct (Z.eq_dec (Z.land op 15) 0) as [E0 | E1];
      [rewrite (proj2 (Z.eqb_eq _ 0) E0) | rewrite (proj2 (Z.eqb_neq _ 0) E1);
                                           destruct (Z_le_gt_dec (Z.land op 15) bits) as [Le | Gt];
                                           [rewrite (proj2 (Z.leb_le (Z.land op 15) bits) Le) | rewrite (proj2 (Z.leb_gt (Z.land op 15) bits) ltac:(lia))]];
      cbv iota; symex_pc_lit.
    - symexF_open s6a_segs lxE_C 40%nat [false; false; false; false; true]
        [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (18, EVar 34%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60);
         (38%nat, 2^60); (39%nat, 2^60)]
        NoRegions [FA; op; bits; ZP; PW; AddrA.f_ib_in; S + 116; S + 140] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LX0" G end.
      exists R'. split; [rewrite <- HL15 in Hms; hms Hms|].
      split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia] | fr_done Hfr].
    - symexF_open s6a_segs lxE_C 40%nat [false; false; false; false; false; false; true]
        [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (18, EVar 34%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60);
         (38%nat, 2^60); (39%nat, 2^60)]
        NoRegions [FA; op; bits; ZP; PW; AddrA.f_ib_in; S + 116; S + 140] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXH" G end.
      exists R'. split; [rewrite <- HL15 in Hms; hms Hms|].
      split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia] | fr_done Hfr].
    - symexF_open s6a_segs lxE_C 40%nat [false; false; false; false; false; false; false]
        [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
         RVal (EVar 39%nat)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (18, EVar 34%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60);
         (38%nat, 2^60); (39%nat, 2^60)]
        NoRegions [FA; op; bits; ZP; PW; AddrA.f_ib_in; S + 116; S + 140] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXM" G end.
      exists R'. split; [rewrite <- HL15 in Hms; hms Hms|].
      split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia] | fr_done Hfr].
  Qed.
End Entry.

Section Add.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S e hold bits len : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw e.
  Hypothesis H27 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H20 : getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : e <= bits < 64.
  Hypothesis Hlen : 0 <= len < 2 ^ 16.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 (S + 108).
  Hypothesis C92 : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma lx_add :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lx_D) M s6a_rom)
                  (mkst R' (zw dist_S) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + BITSv hold e))) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ e) /\ getr R' 18 = zw (bits - e)
      /\ (forall q, reg_in q [11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H27 H18 H20 HFA HS He Hh Hb Hlen DSF AmF AmS ZS C416 C92 W92 Rf Rs Rsh.
    pose proof (BITSv_bound hold e ltac:(lia)) as Bi.
    assert (P15 : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold lx_D, dist_S. symex_pc_lit.
    symexF_open s6a_segs lxS_C 20%nat [false]
      [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (27, EVar 34%nat); (18, EVar 35%nat); (20, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^16)]
      NoRegions [FA; e; hold; bits; (S + 108) / 2 ^ 3 + 2147450880; S + 108; len] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1b18))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXA" G end.
    exists R'. split; [symex_pc_lit; rewrite ?ls_idx0_probe, ?ls_idx0_probe' in Hms by lia;
                       rewrite ?Z.mod_small in Hms by lia; rewrite ?szwrap32_small in Hms by lia;
                       lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS-LXA" T; fail] end|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia | fr_done Hfr].
  Qed.
End Add.
End FXG.
