(* ZIB_A, arm group LEN (g-residue,           ): NEEDBITS(extra) for a distance code's extra bits on the dsl ASan
   image, in the footprint form (the loop head part derived from IbA_LenExt1b by                     ).
   zlib 1.4 (G, subagent of           ,           ; paths by                      ): dx_H = + 0x1e8c, dx_R = + 0x1e9c,
   dx_P = + 0x1ea8. The loop keeps &extra's shadow address in a3 (IbA_DistExt1a.dx_entry loads it; in()'s return
   reloads it from frame 344).
   - dx_have: from the loop head dx_H with have != 0 to the pull dx_P;
   - dx_call: have = 0: in(in_desc (frame 432), &next) through s10, ra = dx_R;
   - dx_ret_ok / dx_ret_null: from dx_R: a3 := frame 344, then on to dx_P when in() served, else to the in() failure
     stub + 0x2720 (so the return path writes a3 as well as s5);
   - dx_pull: from dx_P one byte off next (its shadow: 0, or a partial granule the byte lies in), &extra's shadow
     checked through a3, hold += byte << bits, bits + 8, have - 1, a0 = extra (through frame 40); bits >= extra
     goes to IbA_DistExt1a.dx_D, else back to dx_H. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_LenFast2a IbA_DistPre IbA_DistExt1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].

Definition dx_P : Z := (addr! (AddrA.f_inflateBack + 0x1ea8)).   (* the pull *)
Definition dx_R : Z := (addr! (AddrA.f_inflateBack + 0x1e9c)).   (* in()'s return *)
Definition dxP_C : cfg := CFG [] [] [] [dx_P] [].
Definition dxI_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition dxN_C : cfg := CFG [] [] [] [pcb_innull] [].
Definition dxL_C : cfg := CFG [] [] [] [dx_D; dx_H] [].

Lemma dx_R_ret : ret_ok (zw dx_R).
Proof. unfold dx_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma dx_have : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_H) M s6a_rom) (mkst R' (zw dx_P) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold dx_H, dx_P. symex_pc_lit.
  symexF_open s6a_segs dxP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e8c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXV" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma dx_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw dx_R
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP H9 H21 H23 H26 HFA HNF HC C432 Rf. unfold dx_H. symex_pc_lit.
  symexF_open s6a_segs dxI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e8c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold dx_R; reflexivity| fr_done Hfr].
Qed.

Lemma dx_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA SX n : Z),
  getr R 9 = zw FA -> getr R 10 = zw n -> 0 < FA < 2 ^ 59 -> 0 <= SX < 2 ^ 60 -> 0 < n < 2 ^ 31 ->
  cell s6a_segs M (FA + 344) 8 SX -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_R) M s6a_rom) (mkst R' (zw dx_P) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 13 = zw SX
    /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA SX n H9 H10 HFA HSX Hn C344 Rf. unfold dx_R, dx_P. symex_pc_lit.
  symexF_open s6a_segs dxP_C 5%nat [false] [RVal (EVar 34%nat)] [(9, EVar 32%nat); (10, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^60)]
    NoRegions [FA; n; SX] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e9c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXO" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma dx_ret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA SX : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> 0 < FA < 2 ^ 59 -> 0 <= SX < 2 ^ 60 ->
  cell s6a_segs M (FA + 344) 8 SX -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_R) M s6a_rom) (mkst R' (zw pcb_innull) M s6a_rom)
    /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA SX H9 H10 HFA HSX C344 Rf. unfold dx_R, pcb_innull. symex_pc_lit.
  symexF_open s6a_segs dxN_C 5%nat [true] [RVal (EVar 33%nat)] [(9, EVar 32%nat); (10, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^60)]
    NoRegions [FA; SX] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e9c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXN" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S e hold bits have nx byte P L : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
  Hypothesis H13 : getr R 13 = zw ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits < e.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C32 : cell s6a_segs M (FA + 40) 8 (S + 116).
  Hypothesis C100 : cell s6a_segs M (S + 116) 4 e.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Definition dxp_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (** one byte off next (zlib 1.4: &extra's shadow address is kept in a3; &extra is reloaded from frame 40) *)
  Lemma dx_pull :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dx_P) M s6a_rom)
                  (mkst R' (zw (if e <=? bits + 8 then dx_D else dx_H)) dxp_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw e
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H26 H18 H21 H13 HFA HNF HS He Hh Hb Hhv Hby HP HL HPL Hx DPN DNS DNF AmF AmN AmS AmP ZS Zp
              Cnx Cby C32 C100 WN Rf Rs Rsh Rn Rp Rpsh.
    assert (P15 : 2 ^ bits <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in H24, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DNF.
    unfold dx_P, dxp_mem, dx_D, dx_H.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z_le_gt_dec e (bits + 8)) as [Le | Gt];
      [rewrite (proj2 (Z.leb_le e (bits + 8)) Le) | rewrite (proj2 (Z.leb_gt e (bits + 8)) ltac:(lia))]; cbv iota;
      symex_pc_lit;
      (destruct (Z.eq_dec k 0) as [-> | Hk0]; [| pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2)]).
    - symexF_open s6a_segs dxL_C 30%nat [false; false; false]
          [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(23, EVar 32%nat); (25, ELit 2147450880); (9, EVar 33%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (21, EVar 37%nat); (13, EVar 34%nat)]
          [(32%nat, 2^48); (33%nat, 2^59); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
           (39%nat, 2^47); (40%nat, 256); (41%nat, 16); (42%nat, 2^60)]
          NoRegions [NF + 32; FA; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; 0; nx; byte; e; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1ea8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (21%bv : reg)|]);
           (split; [regv HR (10%bv : reg)|]); fr_done Hfr.
    - symexF_open s6a_segs dxL_C 30%nat [true; true; false; false]
          [RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(23, EVar 32%nat); (25, ELit 2147450880); (9, EVar 33%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (21, EVar 37%nat); (13, EVar 34%nat)]
          [(32%nat, 2^48); (33%nat, 2^59); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
           (38%nat, 8); (39%nat, 2^47); (40%nat, 256); (41%nat, 16); (42%nat, 2^60)]
          NoRegions [NF + 32; FA; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; k; nx; byte; e; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1ea8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (21%bv : reg)|]);
           (split; [regv HR (10%bv : reg)|]); fr_done Hfr.
    - symexF_open s6a_segs dxL_C 30%nat [false; false; true]
          [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(23, EVar 32%nat); (25, ELit 2147450880); (9, EVar 33%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (21, EVar 37%nat); (13, EVar 34%nat)]
          [(32%nat, 2^48); (33%nat, 2^59); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
           (39%nat, 2^47); (40%nat, 256); (41%nat, 16); (42%nat, 2^60)]
          NoRegions [NF + 32; FA; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; 0; nx; byte; e; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1ea8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (21%bv : reg)|]);
           (split; [regv HR (10%bv : reg)|]); fr_done Hfr.
    - symexF_open s6a_segs dxL_C 30%nat [true; true; false; true]
          [RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(23, EVar 32%nat); (25, ELit 2147450880); (9, EVar 33%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (21, EVar 37%nat); (13, EVar 34%nat)]
          [(32%nat, 2^48); (33%nat, 2^59); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
           (38%nat, 8); (39%nat, 2^47); (40%nat, 256); (41%nat, 16); (42%nat, 2^60)]
          NoRegions [NF + 32; FA; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; k; nx; byte; e; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1ea8))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXP" G end.
      all: exists R'; split; [hms Hms|];
           (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (21%bv : reg)|]);
           (split; [regv HR (10%bv : reg)|]); fr_done Hfr.
  Qed.
End Pull.
End FXG.
