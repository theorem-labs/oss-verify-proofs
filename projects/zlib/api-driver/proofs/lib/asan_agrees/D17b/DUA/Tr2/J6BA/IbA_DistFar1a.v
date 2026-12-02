(* ZIB_A, arm group LEN (g-residue,           ): the distance-too-far check on the dsl ASan image, in the footprint form.
   zlib 1.4 (G, subagent of           ,           ): dist_F = + 0x1f90, df_B = + 0x1fdc, dist_M = + 0x2018.
   - df_check: from dist_F (a2 = &offset, s3 = left): offset's shadow checked through frame 336, wsize's and whave's
     through frames 320 / 280 (their addresses in frames 328 / 288); offset <= wsize - (whave < wsize ? left : 0)
     goes to MATCH's head dist_M (the target of l.125987 `bgeu a1,a0,+0x2018`; 1.3.1 had more code in between and
     the lead tree's + 0x2060 was a stale renumbering), else falls into df_B;
   - df_bad: from df_B (path F F T): strm->msg := "invalid distance too far back" (.str.11) behind the shadow check
     of &msg, a2 := put's spill (frame 296), the shadow check of &mode, mode := BAD (+ 0x2008), then the dispatch's
     rejoin + 0x364: &mode's shadow again and frame 392 := s3 (left), to the dispatch + 0x378. As
     IbA_DistExt1a.dx_bad. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistPre IbA_DistExt1a.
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

Local Ltac side_step :=
  first [ match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    repeat side_step;
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_M : Z := (addr! (AddrA.f_inflateBack + 0x2018)).   (* MATCH's head: `ld a2,296(s1)` (put), l.126003 *)
Definition df_B : Z := (addr! (AddrA.f_inflateBack + 0x1fdc)).     (* too far back *)
Definition dfC_C : cfg := CFG [] [] [] [dist_M; df_B] [].
(* the C's bound: wsize - (whave < wsize ? left : 0) *)
Definition df_lim (ws wh left : Z) : Z := ws - (if wh <? ws then left else 0).

Lemma df_check : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S off ws wh left : Z),
  getr R 9 = zw FA -> getr R 12 = zw (S + 112) -> getr R 19 = zw left -> getr R 25 = zw SHB ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= off < 2 ^ 31 -> 0 < ws < 2 ^ 31 -> 0 <= wh < 2 ^ 31 ->
  0 <= left <= ws ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) ->
  cell s6a_segs M (FA + 280) 8 (shadow_of (S + 76)) -> cell s6a_segs M (FA + 328) 8 (S + 72) ->
  cell s6a_segs M (FA + 288) 8 (S + 76) ->
  cell s6a_segs M (S + 112) 4 off -> cell s6a_segs M (S + 72) 4 ws -> cell s6a_segs M (S + 76) 4 wh ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_F) M s6a_rom)
                (mkst R' (zw (if off <=? df_lim ws wh left then dist_M else df_B)) M s6a_rom)
    /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S off ws wh left H9 H12 H22 H24 HFA HS HSa Ho Hws Hwh Hl DS AmS AmF ZS C336 C320 C304 C328 C280
    C96 C60 C64 Rf Rs Rsh.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 76) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh64.
  pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60. pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64.
  unfold SHB in R60, R64, H24.
  assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold dist_F.
  destruct (Z_le_gt_dec off (df_lim ws wh left)) as [Ok | Far];
    [rewrite (proj2 (Z.leb_le off (df_lim ws wh left)) Ok)
    | rewrite (proj2 (Z.leb_gt off (df_lim ws wh left)) ltac:(lia))]; cbv iota;
    unfold df_lim, dist_M, df_B in *;
    (destruct (Z_lt_le_dec wh ws) as [Wl | Wg];
       [rewrite (proj2 (Z.ltb_lt wh ws) Wl) in * | rewrite (proj2 (Z.ltb_ge wh ws) Wg) in *]);
    symex_pc_lit;
  lazymatch goal with
    | Hok : off <= _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; true]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^31); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^31);
         (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^31); (42%nat, 2^60); (43%nat, 2^31)]
        NoRegions [FA; S + 112; left; 0; (S + 112) / 2 ^ 3 + 2147450880; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1f90))) M s6a_rom) R' HR Hfr Hms
    | Hfar : off > _ |- _ =>
      symexF_open s6a_segs dfC_C 30%nat [false; false; false; false]
        [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
         RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat)]
        [(9, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^31); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^31);
         (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^31); (42%nat, 2^60); (43%nat, 2^31)]
        NoRegions [FA; S + 112; left; 0; (S + 112) / 2 ^ 3 + 2147450880; shadow_of (S + 72); off; shadow_of (S + 76);
                   S + 72; ws; S + 76; wh]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1f90))) M s6a_rom) R' HR Hfr Hms
    end.
  27: sfo_acc. 26: sfo_sok. 25: sfo_fb. 24: sfo_vb. 23: sfo_pins. 22: sfo_sc.
  20: sfo_acc. 19: sfo_sok. 18: sfo_fb. 17: sfo_vb. 16: sfo_pins. 15: sfo_sc.
  13: sfo_acc. 12: sfo_sok. 11: sfo_fb. 10: sfo_vb. 9: sfo_pins. 8: sfo_sc.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_rd.
  all: try side.
  all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DFC" G end.
  all: exists R'; split; [hms Hms | fr_done Hfr].
Qed.

(** too far back: strm->msg, mode := BAD, to the dispatch *)
Lemma df_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW left : Z),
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
  exists R', mstepsF s6a_segs RNG (mkst R (zw df_B) M s6a_rom)
                (mkst R' (zw pcb_disp)
                      (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__11)) (zw (S + 8))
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
  unfold df_B, pcb_disp, BAD in *. symex_pc_lit.
  symexF_open s6a_segs llD_C 30%nat [false; false; true]
    [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (ELit 0);
     RVal (EVar 37%nat); RVal (ELit 16209); RVal (ELit 0)]
    [(9, EVar 32%nat); (19, EVar 38%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^63); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^60)]
    NoRegions [FA; shadow_of (ZP + 48); PW; ZP + 48; shadow_of (S + 8); S + 8; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1fdc))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DFB" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.
End FXG.
