(* ZIB_A, arm group LEN (g-residue,           ): MATCH's byte loop and a trip's end on the dsl ASan image
   (infback.c [:578-581]), in the footprint form:
   - dk_byte: from the byte loop's head dk_L (+0x2160; a0 = s6 = put, a2 = from - put as dp - dn, a4 = the bytes
     left of the trip): from's shadow (0, or a partial granule from lies in), put's shadow (the same), *put = *from,
     a0 = s6 = a5 = put + 1, a4 - 1; a4 = 1 goes to the trip's end dk_X (+0x21c0), else back to dk_L;
   - dk_end: from dk_X: frame 288 := put (a5), length's shadow through frame 344, s6 := left (frame 400) - copy (a3),
     a1 = put; length != 0 goes back to the trip's head IbA_DistCopy1a.dk_H, else to the dispatch. *)
(* zlib 1.4 (G, subagent of           ,           ), what holds NOW where the comment above differs: dk_L = + 0x210c,
   dk_X = + 0x216c. In the byte loop a0 and s3 are put, a5 = put + 1. dk_end (from dk_X): a2 := put (a5); NO store
   of put to the frame; length's shadow is read through s4 (x20); s3 := left (frame 392) - copy (a3); length != 0
   goes back to dk_H (frame 392 still holds the old left: dk_H writes the new one); length = 0 goes through the
   dispatch's rejoin + 0x364 (&mode's shadow through frame 360, frame 392 := s3) to the dispatch + 0x378. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistCopy1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].

Definition dk_X : Z := (addr! (AddrA.f_inflateBack + 0x216c)).    (* a trip's end *)
Definition dkB_C : cfg := CFG [] [] [] [dk_L; dk_X] [].
Definition dkE_C : cfg := CFG [] [] [] [dk_H; pcb_disp] [].

Section Byte.
  Variables (M : word -> option byte) (R : bvmap 5 word) (W WN p dp dn c b : Z).
  Variable RNG : footprint.
  Hypothesis H10 : getr R 10 = zw p.
  Hypothesis H22 : getr R 19 = zw p.
  Hypothesis H12 : getr R 12 = zw (dp - dn).
  Hypothesis H14 : getr R 14 = zw c.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis HW : 0 <= W.
  Hypothesis HWN : 0 < WN.
  Hypothesis HWT : W + WN <= 2 ^ 47.
  Hypothesis Hp : W <= p < W + WN.
  Hypothesis Hf : W <= p + (dp - dn) < W + WN.
  Hypothesis Hdp : 0 <= dp < 2 ^ 31.
  Hypothesis Hdn : 0 <= dn < 2 ^ 31.
  Hypothesis Hc : 1 <= c < 2 ^ 31.
  Hypothesis Hb : 0 <= b < 256.
  Hypothesis AmW : LayoutA.amem_rng W WN.
  Hypothesis ZW : shz s6a_segs M W WN.
  Hypothesis Cb : cell s6a_segs M (p + (dp - dn)) 1 b.
  Hypothesis WP : forall x : word, p <= bv_unsigned x < p + 1 -> M x <> None.
  Hypothesis RW : rng RNG W WN.
  Hypothesis RWsh : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WN - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).

  Local Tactic Notation "walk" constr(D) constr(kf) constr(kp) ident(R') ident(HR) ident(Hfr) ident(Hms) :=
    symexF_open s6a_segs dkB_C 30%nat D
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(10, EVar 32%nat); (19, EVar 32%nat); (12, ESub (EVar 33%nat) (EVar 34%nat)); (14, EVar 35%nat);
       (25, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)]
      NoRegions [p; dp; dn; c; kf; kp; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x210c))) M s6a_rom) R' HR Hfr Hms.

  (** one byte: *put = *from, put++, a4-- *)
  Lemma dk_byte :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dk_L) M s6a_rom)
                  (mkst R' (zw (if c =? 1 then dk_X else dk_L)) (wbytes M (zw p) (Z_to_le_bytes 1 b)) s6a_rom)
      /\ getr R' 10 = zw (p + 1) /\ getr R' 19 = zw (p + 1) /\ getr R' 15 = zw (p + 1) /\ getr R' 14 = zw (c - 1)
      /\ (forall q, reg_in q [10; 11; 14; 15; 16; 19]%bv = false -> getr R' q = getr R q).
  Proof using H10 H22 H12 H14 H24 HW HWN HWT Hp Hf Hdp Hdn Hc Hb AmW ZW Cb WP RW RWsh.
    pose proof (shadow_of_range p ltac:(lia)) as Rp. rewrite shadow_of_div in Rp.
    pose proof (shadow_of_range (p + (dp - dn)) ltac:(lia)) as Rf. rewrite shadow_of_div in Rf.
    unfold SHB in H24, Rp, Rf.
    destruct (sh_byte s6a_segs M W WN (p + (dp - dn)) ZW HW HWN ltac:(lia) Hf) as (kf & Hkf & Hokf & Rkf).
    destruct (sh_byte s6a_segs M W WN p ZW HW HWN ltac:(lia) Hp) as (kp & Hkp & Hokp & Rkp).
    unfold dk_L, dk_X.
    destruct (Z.eq_dec c 1) as [E1 | N1];
      [rewrite (proj2 (Z.eqb_eq c 1) E1) | rewrite (proj2 (Z.eqb_neq c 1) N1)]; cbv iota; symex_pc_lit;
      (destruct (Z.eq_dec kf 0) as [Ef | Nf];
         [| pose proof (addr_slow1 (p + (dp - dn)) kf ltac:(lia) Hokf Nf) as (Sf1 & Sf2)]);
      (destruct (Z.eq_dec kp 0) as [Ep | Np]; [| pose proof (addr_slow1 p kp ltac:(lia) Hokp Np) as (Sp1 & Sp2)]).
    8: walk ([true; true; true; true; true]) kf kp R' HR Hfr Hms.
    13: sfo_acc. 12: sfo_sok. 11: sfo_fb. 10: sfo_vb. 9: sfo_pins. 8: sfo_sc.
    7: walk ([true; true; false; true]) kf kp R' HR Hfr Hms.
    12: sfo_acc. 11: sfo_sok. 10: sfo_fb. 9: sfo_vb. 8: sfo_pins. 7: sfo_sc.
    6: walk ([false; true; true; true]) kf kp R' HR Hfr Hms.
    11: sfo_acc. 10: sfo_sok. 9: sfo_fb. 8: sfo_vb. 7: sfo_pins. 6: sfo_sc.
    5: walk ([false; false; true]) kf kp R' HR Hfr Hms.
    10: sfo_acc. 9: sfo_sok. 8: sfo_fb. 7: sfo_vb. 6: sfo_pins. 5: sfo_sc.
    4: walk ([true; true; true; true; false]) kf kp R' HR Hfr Hms.
    9: sfo_acc. 8: sfo_sok. 7: sfo_fb. 6: sfo_vb. 5: sfo_pins. 4: sfo_sc.
    3: walk ([true; true; false; false]) kf kp R' HR Hfr Hms.
    8: sfo_acc. 7: sfo_sok. 6: sfo_fb. 5: sfo_vb. 4: sfo_pins. 3: sfo_sc.
    2: walk ([false; true; true; false]) kf kp R' HR Hfr Hms.
    7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
    1: walk ([false; false; false]) kf kp R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try exact Rkf.
    all: try exact Rkp.
    all: try (rewrite (Z.add_comm (dp - dn) p); exact Sf1).
    all: try (rewrite ?(Z.mod_small (dp - dn + p) (2 ^ 64)) by lia; rewrite (Z.add_comm (dp - dn) p); exact Rkf).
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DKY" G end.
    all: exists R'; split; [hms Hms|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (19%bv : reg)|]); (split; [regv HR (15%bv : reg)|]);
         (split; [regv HR (14%bv : reg) | fr_done Hfr]).
  Qed.
End Byte.

(** a trip's end: a2 := put, left -= copy; length != 0 goes back to the trip's head, else through the dispatch's
    rejoin (frame 392 := left) to the dispatch *)
Lemma dk_end : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S P cp len left : Z),
  getr R 9 = zw FA -> getr R 15 = zw P -> getr R 13 = zw cp -> getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880) ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= P < 2 ^ 48 -> 0 <= cp <= left -> left < 2 ^ 31 ->
  0 <= len < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 416) 8 (S + 108) ->
  cell s6a_segs M (FA + 392) 8 left -> cell s6a_segs M (S + 108) 4 len ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dk_X) M s6a_rom)
                (mkst R' (zw (if len =? 0 then pcb_disp else dk_H))
                      (if len =? 0 then wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 (left - cp)) else M) s6a_rom)
    /\ getr R' 19 = zw (left - cp) /\ getr R' 12 = zw P
    /\ (forall q, reg_in q [10; 12; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S P cp len left H9 H15 H13 H20 HFA HS HSa HP Hc Hl Hlen DS AmS AmF ZS C416 C400 Clen C360 Sh8
    W392 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 108) AmS AmF ltac:(lia)) as F92.
  rewrite shadow_of_div in F92.
  unfold dk_X, dk_H, pcb_disp.
  destruct (Z.eq_dec len 0) as [E0 | N0];
    [rewrite (proj2 (Z.eqb_eq len 0) E0) | rewrite (proj2 (Z.eqb_neq len 0) N0)]; cbv iota; symex_pc_lit.
  2: symexF_open s6a_segs dkE_C 20%nat [false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
        [(9, EVar 32%nat); (15, EVar 33%nat); (13, EVar 34%nat); (20, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31);
         (38%nat, 2^31); (39%nat, 2^60)]
        NoRegions [FA; P; cp; (S + 108) / 2 ^ 3 + 2147450880; S + 108; len; left; shadow_of (S + 8)] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x216c))) M s6a_rom) R' HR Hfr Hms.
  7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
  1: symexF_open s6a_segs dkE_C 20%nat [false; false; true]
        [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (15, EVar 33%nat); (13, EVar 34%nat); (20, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31);
         (38%nat, 2^31); (39%nat, 2^60)]
        NoRegions [FA; P; cp; (S + 108) / 2 ^ 3 + 2147450880; S + 108; len; left; shadow_of (S + 8)] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x216c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKN" G end.
  all: exists R'; split; [hms Hms|];
       (split; [regv HR (19%bv : reg)|]); (split; [regv HR (12%bv : reg) | fr_done Hfr]).
Qed.
End FXG.
