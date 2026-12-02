(* ZIB_A, arm group LEN (g-residue,           ): the distance symbol's tail on the dsl ASan image, in the footprint form,
   from ds_E (a1 = op & 64, a3 = op, a4 = val). zlib 1.4 (G, subagent of           ,           ; paths by
                        ): ds_E = + 0x1e38, dx_B = + 0x1f10, dx_H = + 0x1e8c, dx_D = + 0x1f50, dist_F = + 0x1f90.
   - dx_inv: op & 64 (an invalid distance code) to dx_B;
   - dx_bad: from dx_B (path F T T): strm->msg := "invalid distance code" (.str.10) behind the shadow check of &msg,
     a2 := put's spill (frame 296), the shadow check of &mode, mode := BAD (+ 0x2008), then the dispatch's rejoin
     + 0x364: &mode's shadow again and frame 392 := s3 (left), to the dispatch + 0x378. As unit-d's IbA_LenLit1a.ll_bad;
   - dx_entry: no 64: frame 336 := the shadow address of &offset (frame 48), offset := val, &extra's shadow checked
     through frame 344, extra := op & 15 (frame 40); extra = 0 goes to the too-far check dist_F with a2 = &offset;
     else a3 := frame 344 (the shadow address of &extra, which the NEEDBITS loop keeps), extra is read back, and
     bits >= extra goes to dx_D, else to the NEEDBITS loop head dx_H;
   - dx_add: from dx_D (a0 = extra): offset's shadow checked through frame 336, offset += BITS(extra), hold >>= extra,
     bits -= extra, a2 = &offset, to dist_F. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistPre IbA_DistSym2a.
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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dx_B : Z := (addr! (AddrA.f_inflateBack + 0x1f10)).     (* an invalid distance code *)
Definition dist_F : Z := (addr! (AddrA.f_inflateBack + 0x1f90)).   (* the too-far check *)
Definition dx_D : Z := (addr! (AddrA.f_inflateBack + 0x1f50)).     (* the extra bits in hand: add them *)
Definition dx_H : Z := (addr! (AddrA.f_inflateBack + 0x1e8c)).     (* NEEDBITS(extra)'s loop head *)
Definition dxB_C : cfg := CFG [] [] [] [dx_B] [].
Definition dxE_C : cfg := CFG [] [] [] [dist_F; dx_D; dx_H] [].
Definition dxF_C : cfg := CFG [] [] [] [dist_F] [].
Definition dx_target (e bits : Z) : Z := if e =? 0 then dist_F else if e <=? bits then dx_D else dx_H.

(** op & 64: an invalid distance code *)
Lemma dx_inv : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (op : Z),
  getr R 11 = zw (Z.land op 64) -> Z.land op 64 <> 0 -> 0 <= Z.land op 64 < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ds_E) M s6a_rom) (mkst R' (zw dx_B) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R op H11 H64 Hr. unfold ds_E, dx_B. symex_pc_lit.
  symexF_open s6a_segs dxB_C 5%nat [true] (@nil (option expr)) [(11, EVar 32%nat)] [(32%nat, 2^64)]
    NoRegions [Z.land op 64] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e38))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXI" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

(** strm->msg := "invalid distance code", mode := BAD, to the dispatch *)
Lemma dx_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW left : Z),
  getr R 9 = zw FA -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= PW < 2 ^ 63 ->
  0 <= left < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
  LayoutA.amem_rng S 7176 -> LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 296) 8 PW ->
  cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) -> cell s6a_segs M (shadow_of (ZP + 48)) 1 0 ->
  cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 272) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dx_B) M s6a_rom)
                (mkst R' (zw pcb_disp)
                      (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__10)) (zw (S + 8))
                                      (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 12 = zw PW /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP PW left H9 H19 HFA HS HSa HZ HZa HPW Hl DS DZS DZF AmS AmZ AmF C296 C184 ShZ C192 C368 Sh8
    C376 C256 WZ W8 W392 Rf Rs Rsh Rz Rzsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ.
  unfold SHB in R8, RZ.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as A8Z.
  pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZ.
  unfold dx_B, pcb_disp, BAD in *. symex_pc_lit.
  symexF_open s6a_segs llD_C 30%nat [false; true; true]
    [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0);
     RVal (EVar 37%nat); RVal (ELit 16209); RVal (ELit 0)]
    [(9, EVar 32%nat); (19, EVar 38%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^63); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^60)]
    NoRegions [FA; shadow_of (ZP + 48); PW; ZP + 48; shadow_of (S + 8); S + 8; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1f10))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc_e. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXB" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S op val bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H11 : getr R 11 = zw (Z.land op 64).
  Hypothesis H13 : getr R 13 = zw op.
  Hypothesis H14 : getr R 14 = zw val.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hop : 16 <= op < 256.
  Hypothesis H64 : Z.land op 64 = 0.
  Hypothesis Hv : 0 <= val < 2 ^ 16.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C40 : cell s6a_segs M (FA + 48) 8 (S + 112).
  Hypothesis C176 : cell s6a_segs M (FA + 344) 8 ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis C32 : cell s6a_segs M (FA + 40) 8 (S + 116).
  Hypothesis W336 : forall x : word, FA + 336 <= bv_unsigned x < FA + 344 -> M x <> None.
  Hypothesis W96 : forall x : word, S + 112 <= bv_unsigned x < S + 120 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition dx_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (FA + 336)) (Z_to_le_bytes 8 ((S + 112) / 2 ^ 3 + 2147450880))) (zw (S + 112))
                   (Z_to_le_bytes 4 val)) (zw (S + 116)) (Z_to_le_bytes 4 (Z.land op 15)).

  Lemma dx_entry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ds_E) M s6a_rom)
                  (mkst R' (zw (dx_target (Z.land op 15) bits)) dx_mem s6a_rom)
      /\ getr R' 10 = zw (Z.land op 15) /\ (Z.land op 15 = 0 -> getr R' 12 = zw (S + 112))
      /\ (Z.land op 15 <> 0 -> getr R' 13 = zw ((S + 116) / 2 ^ 3 + 2147450880))
      /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H11 H13 H14 H18 H24 HFA HS Hop H64 Hv Hb DSF AmF AmS ZS C40 C176 C32 W336 W96 Rf Rs Rsh.
    assert (He : 0 <= Z.land op 15 <= 15).
    { replace (Z.land op 15) with (op mod 16).
      - pose proof (Z.mod_pos_bound op 16 ltac:(lia)). lia.
      - change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. }
    assert (HL15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
    assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold SHB in H24.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ds_E, dx_target, dx_mem, dist_F, dx_D, dx_H.
    destruct (Z.eq_dec (Z.land op 15) 0) as [E0 | E1];
      [rewrite (proj2 (Z.eqb_eq _ 0) E0) | rewrite (proj2 (Z.eqb_neq _ 0) E1);
                                           destruct (Z_le_gt_dec (Z.land op 15) bits) as [Le | Gt];
                                           [rewrite (proj2 (Z.leb_le (Z.land op 15) bits) Le)
                                           | rewrite (proj2 (Z.leb_gt (Z.land op 15) bits) ltac:(lia))]];
      cbv iota; symex_pc_lit.
    3: symexF_open s6a_segs dxE_C 30%nat [false; false; false; false; false; false]
          [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
          [(9, EVar 32%nat); (11, EVar 33%nat); (13, EVar 34%nat); (14, EVar 35%nat); (18, EVar 36%nat);
           (25, ELit 2147450880)]
          [(32%nat, 2^59); (33%nat, 1); (34%nat, 256); (35%nat, 2^16); (36%nat, 64); (38%nat, 2^60); (39%nat, 2^60);
           (40%nat, 2^60)]
          NoRegions [FA; Z.land op 64; op; val; bits; 0; S + 112; (S + 116) / 2 ^ 3 + 2147450880; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e38))) M s6a_rom) R' HR Hfr Hms.
    8: sfo_acc. 7: sfo_sok. 6: sfo_fb. 5: sfo_vb. 4: sfo_pins. 3: sfo_sc.
    2: symexF_open s6a_segs dxE_C 30%nat [false; false; false; false; false; true]
          [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
          [(9, EVar 32%nat); (11, EVar 33%nat); (13, EVar 34%nat); (14, EVar 35%nat); (18, EVar 36%nat);
           (25, ELit 2147450880)]
          [(32%nat, 2^59); (33%nat, 1); (34%nat, 256); (35%nat, 2^16); (36%nat, 64); (38%nat, 2^60); (39%nat, 2^60);
           (40%nat, 2^60)]
          NoRegions [FA; Z.land op 64; op; val; bits; 0; S + 112; (S + 116) / 2 ^ 3 + 2147450880; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e38))) M s6a_rom) R' HR Hfr Hms.
    7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
    1: symexF_open s6a_segs dxE_C 30%nat [false; false; false; true]
          [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
          [(9, EVar 32%nat); (11, EVar 33%nat); (13, EVar 34%nat); (14, EVar 35%nat); (18, EVar 36%nat);
           (25, ELit 2147450880)]
          [(32%nat, 2^59); (33%nat, 1); (34%nat, 256); (35%nat, 2^16); (36%nat, 64); (38%nat, 2^60); (39%nat, 2^60);
           (40%nat, 2^60)]
          NoRegions [FA; Z.land op 64; op; val; bits; 0; S + 112; (S + 116) / 2 ^ 3 + 2147450880; S + 116]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1e38))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXE" G end.
    all: exists R'; split; [rewrite <- HL15 in Hms; hms Hms|];
         (split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia]|]).
    - split; [intros _; symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [intros E; contradiction | fr_done Hfr].
    - split; [intros E; contradiction|].
      split; [intros _; symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
    - split; [intros E; contradiction|].
      split; [intros _; symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
  Qed.
End Entry.

Section Add.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S e hold bits off : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw e.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : e <= bits < 64.
  Hypothesis Hoff : 0 <= off < 2 ^ 16.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C336 : cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880).
  Hypothesis C40 : cell s6a_segs M (FA + 48) 8 (S + 112).
  Hypothesis C96 : cell s6a_segs M (S + 112) 4 off.
  Hypothesis W96 : forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma dx_add :
    exists R', mstepsF s6a_segs RNG (mkst R (zw dx_D) M s6a_rom)
                  (mkst R' (zw dist_F) (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (off + BITSv hold e))) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ e) /\ getr R' 18 = zw (bits - e) /\ getr R' 12 = zw (S + 112)
      /\ (forall q, reg_in q [11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H26 H18 HFA HS He Hh Hb Hoff DSF AmF AmS ZS C336 C40 C96 W96 Rf Rs Rsh.
    pose proof (BITSv_bound hold e ltac:(lia)) as Bi.
    assert (P15 : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold dx_D, dist_F. symex_pc_lit.
    symexF_open s6a_segs dxF_C 20%nat [false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (27, EVar 34%nat); (18, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^16)]
      NoRegions [FA; e; hold; bits; (S + 112) / 2 ^ 3 + 2147450880; S + 112; off] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1f50))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try (rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia).
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DXA" G end.
    exists R'. split; [symex_pc_lit; rewrite ?ls_idx0_probe, ?ls_idx0_probe' in Hms by lia;
                       rewrite ?Z.mod_small in Hms by lia; rewrite ?szwrap32_small in Hms by lia;
                       lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms
                                                                      | |- _ => idtac "HMS-DXA" T; fail end end|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
  Qed.
End Add.
End FXG.
