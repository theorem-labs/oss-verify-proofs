(* reloc14 cbe953743b7c5e828c755505d248283b *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of               's walks: TABLE after the order loop on the
   dsl ASan image. At the loop's exit +0xa88 (s3 = S + 148 from frame 232; a1 = have): have <= 18 enters the zero fill
   (+0xab4: a0 = s9 = &order[have], a1 = have + 1; the trip head +0xacc keeps have in registers: order[h]'s shadow byte
   (the table's partial last granule), lens[order[h]] = 0 (its shadow byte), a0 / s9 += 2, until h + 1 = 19 -> +0xb3c,
   which stores have = 19 (shadow byte through s6) and a2 = &codes from frame 384); have = 19 skips to +0xb54. There
   state->next = codes, lencode = codes, lenbits = 7 (each shadow byte checked, the shadow addresses to the arm temps
   FA + 0 / 344 / 336), s9 = in_desc from frame 392, and inflate_table(CODES, lens, 19, &next, &lenbits, work) at +0xbd0
   (ra = +0xbd4). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Tab3a.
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(* zlib 1.4 (                       ): the loop's exit +0xa14 loads s8 = &codes from frame 80 (1.3.1: S + 148 from
   frame 232); have <= 18 enters the fill at +0xa40 (s10 = &order[have], a0 = s10, a1 = have + 1), have = 19 jumps to
   +0xae0, the join after the fill's end (+0xac8: have's shadow byte through s3, have = 19 through frame 384). The call's
   setup stores s8 to next and lencode, lenbits = 7, reloads s10 = in() from frame 400 and s4 = nlen's shadow address
   from frame 32; the call's ra is +0xb64. *)
(* the code points: the fill's trip head, its end, the call's setup, inflate_table's return *)
Definition tab_F : Z := (addr! (AddrA.f_inflateBack + 0xa58)).
Definition tab_FE : Z := (addr! (AddrA.f_inflateBack + 0xac8)).
Definition tab_C : Z := (addr! (AddrA.f_inflateBack + 0xae0)).
Definition tab_T : Z := (addr! (AddrA.f_inflateBack + 0xb64)).
Definition itF_C : cfg := CFG [] [] [] [tab_F] [].
Definition itFE_C : cfg := CFG [] [] [] [tab_F; tab_FE] [].
Definition itC_C : cfg := CFG [] [] [] [tab_C] [].
Definition itT_C : cfg := CFG [] [] [] [AddrA.f_inflate_table] [].

(** order[h]'s granule's shadow byte (both bytes of the entry are in it) *)
Lemma order_shadow_at : forall (M : word -> option byte) h, shz s6a_segs M IB_ORDER 38 -> 0 <= h < 19 ->
  exists k, 0 <= k < 8 /\ (k = 0 \/ (IB_ORDER + 2 * h) mod 2 ^ 3 + 1 < k)
    /\ exists bs, rdn s6a_segs M (zw ((IB_ORDER + 2 * h) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros M h Zo Hh. pose proof (iborder_gran h Hh) as (G1 & G2).
  destruct (sh_byte s6a_segs M IB_ORDER 38 (IB_ORDER + 2 * h + 1) Zo ltac:(unfold IB_ORDER; lia) ltac:(lia)
              ltac:(unfold IB_ORDER; lia) ltac:(lia)) as (k & Hk & Hok & Rk).
  exists k. split; [exact Hk|]. split.
  - destruct Hok as [H0|(_ & H1)]; [left; exact H0| right]. change (2 ^ 3) with 8 in G2 |- *. lia.
  - rewrite <- G1. exact Rk.
Qed.

(** the loop's exit with have <= 18: into the zero fill *)
Lemma tab_x_fill : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S h : Z),
  getr R 9 = zw FA -> getr R 11 = zw h -> getr R 26 = zw IB_ORDER ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> 0 <= h <= 18 -> cell s6a_segs M (FA + 80) 8 (S + 1384) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_X) M s6a_rom) (mkst R' (zw tab_F) M s6a_rom)
    /\ getr R' 10 = zw (IB_ORDER + 2 * h) /\ getr R' 26 = zw (IB_ORDER + 2 * h) /\ getr R' 11 = zw (h + 1)
    /\ getr R' 24 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 11; 24; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S h H9 H11 H25 HFA HS Hh C80 FpF FpS FpSs. unfold tab_X, tab_F.
  symexF_open s6a_segs itF_C 20%nat [true] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (11, EVar 33%nat); (26, ELit AddrA.d_inflateBack__order)]
    [(32%nat, 2^59); (33%nat, 19); (34%nat, 2^48)]
    NoRegions [FA; h; S + 1384] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa14))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XFILL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; unfold IB_ORDER; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; unfold IB_ORDER; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the loop's exit with have = 19: straight to the call's setup *)
Lemma tab_x_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S : Z),
  getr R 9 = zw FA -> getr R 11 = zw 19 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> cell s6a_segs M (FA + 80) 8 (S + 1384) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_X) M s6a_rom) (mkst R' (zw tab_C) M s6a_rom)
    /\ getr R' 24 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S H9 H11 HFA HS C80 FpF FpS FpSs. unfold tab_X, tab_C.
  symexF_open s6a_segs itC_C 10%nat [false] [RVal (EVar 33%nat)]
    [(9, EVar 32%nat); (11, ELit 19)]
    [(32%nat, 2^59); (33%nat, 2^48)]
    NoRegions [FA; S + 1384] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa14))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-XSKIP" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** one zero-fill trip: lens[order[h]] = 0, on to h + 1 (or the end when h + 1 = 19) *)
Section Fill.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S h FN : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (IB_ORDER + 2 * h).
  Hypothesis H25 : getr R 26 = zw (IB_ORDER + 2 * h).
  Hypothesis H11 : getr R 11 = zw (h + 1).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSi : AddrA.img_hi <= S.
  Hypothesis Hh : 0 <= h < 19.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis AmO : LayoutA.amem_rng IB_ORDER 38.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zo : shz s6a_segs M IB_ORDER 38.
  Hypothesis RC : roda_clear M.
  Hypothesis C440 : cell s6a_segs M (FA + 440) 8 (S + 168).
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 206 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpO : rng RNG AddrA.d_inflateBack__order 38.
  Hypothesis FpOs : rng RNG (AddrA.d_inflateBack__order / 2 ^ 3 + 2147450880) 5.

  Local Ltac pre :=
    unfold SHB in H24;
    pose proof (shadow_of_range (IB_ORDER + 2 * h) ltac:(unfold IB_ORDER; lia)) as RO;
    pose proof (shadow_of_range (S + 168 + arr_get order_a h * 2 ^ 1) ltac:(pose proof (ib_order_range h Hh); lia)) as RL;
    rewrite shadow_of_div in RO, RL; unfold SHB in RO, RL;
    pose proof (ib_order_range h Hh) as Hov;
    assert (HIO : IB_ORDER = AddrA.d_inflateBack__order) by reflexivity.

  Local Ltac order_rd2 :=
    match goal with
    | |- exists bs, rdn _ _ (zw ?a) 2 = Some bs /\ _ = _ =>
        apply (ib_order_read M a h _ RC); [lia | unfold IB_ORDER; lia | reflexivity]
    end.

  Lemma tab_f_trip : forall k, 0 <= k < 8 -> (k = 0 \/ (IB_ORDER + 2 * h) mod 2 ^ 3 + 1 < k) ->
    (exists bs, rdn s6a_segs M (zw ((IB_ORDER + 2 * h) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) ->
    h + 1 < 19 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_F) M s6a_rom)
                  (mkst R' (zw tab_F) (wbytes M (zw (S + 168 + arr_get order_a h * 2 ^ 1)) (Z_to_le_bytes 2 0)) s6a_rom)
      /\ getr R' 10 = zw (IB_ORDER + 2 * (h + 1)) /\ getr R' 26 = zw (IB_ORDER + 2 * (h + 1))
      /\ getr R' 11 = zw (h + 1 + 1)
      /\ (forall q, reg_in q [10; 11; 12; 13; 26]%bv = false -> getr R' q = getr R q).
  Proof.
    intros k Hk Hok Rk Hlt. pre. unfold tab_F.
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itF_C 40%nat [false; false; true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 33%nat); (11, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 19); (35%nat, 2^48); (36%nat, 20)]
        NoRegions [FA; IB_ORDER + 2 * h; arr_get order_a h; S + 168; h + 1] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa58))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try order_rd2.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FT0" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FT0" T end; fail]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      symexF_open s6a_segs itF_C 40%nat [true; true; false; true] [RVal (EVar 37%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 33%nat); (11, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 19); (35%nat, 2^48); (36%nat, 20); (37%nat, 8)]
        NoRegions [FA; IB_ORDER + 2 * h; arr_get order_a h; S + 168; h + 1; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa58))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try order_rd2.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FT1" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FT1" T end; fail]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (26%bv : reg) as A; rewrite A; f_equal; lia|].
      split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** the fill's last trip (h = 18): on to +0xb3c *)
  Lemma tab_f_last : forall k, 0 <= k < 8 -> (k = 0 \/ (IB_ORDER + 2 * h) mod 2 ^ 3 + 1 < k) ->
    (exists bs, rdn s6a_segs M (zw ((IB_ORDER + 2 * h) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) ->
    h + 1 = 19 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_F) M s6a_rom)
                  (mkst R' (zw tab_FE) (wbytes M (zw (S + 168 + arr_get order_a h * 2 ^ 1)) (Z_to_le_bytes 2 0)) s6a_rom)
      /\ (forall q, reg_in q [10; 11; 12; 13; 26]%bv = false -> getr R' q = getr R q).
  Proof.
    intros k Hk Hok Rk Heq. pre. unfold tab_F, tab_FE.
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs itFE_C 40%nat [false; false; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 33%nat); (11, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 19); (35%nat, 2^48); (36%nat, 20)]
        NoRegions [FA; IB_ORDER + 2 * h; arr_get order_a h; S + 168; h + 1] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa58))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try order_rd2.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL0" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FL0" T end; fail]|].
      fr_done Hfr.
    - destruct Hok as [Hk00 | Hslow]; [contradiction|].
      symexF_open s6a_segs itFE_C 40%nat [true; true; false; false] [RVal (EVar 37%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (10, EVar 33%nat); (26, EVar 33%nat); (11, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 19); (35%nat, 2^48); (36%nat, 20); (37%nat, 8)]
        NoRegions [FA; IB_ORDER + 2 * h; arr_get order_a h; S + 168; h + 1; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xa58))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try order_rd2.
      all: try sh_rd.
      all: try sh_sep.
      all: try side.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL1" G end.
      exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FL1" T end; fail]|].
      fr_done Hfr.
  Qed.
End Fill.

(** the fill's end (zlib 1.4): have's shadow byte through s3, have = 19 through frame 384, to the join +0xae0
    (1.3.1: have through s11, then a2 = &codes from frame 80) *)
Lemma tab_fe : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S : Z),
  getr R 9 = zw FA -> getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880) ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> (S + 7176 <= FA \/ FA + 472 <= S) -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 384) 8 (S + 156) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_FE) M s6a_rom)
                (mkst R' (zw tab_C) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 19)) s6a_rom)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S H9 H22 HFA HS HSa DS Zs C384 WS FpF FpS FpSs. unfold tab_FE, tab_C.
  pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140. rewrite shadow_of_div in R140. unfold SHB in R140.
  symexF_open s6a_segs itC_C 20%nat [true] [RVal (ELit 0); RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^48)]
    NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; S + 156] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xac8))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_rd.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FE" G end.
  exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FE" T end; fail]|].
  fr_done Hfr.
Qed.

(** the call's setup (zlib 1.4): next = lencode = codes (s8), lenbits = 7 (each shadow byte checked), s10 = in() from
    frame 400, s4 = nlen's shadow address from frame 32, the arguments; to inflate_table's entry with ra = +0xb64
    (1.3.1: s9 = in_desc from frame 432) *)
Lemma tab_call_codes : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S FN : Z),
  getr R 9 = zw FA -> getr R 24 = zw (S + 1384) -> getr R 25 = zw SHB ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA FN -> 472 <= FN ->
  shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 128) 8 (S + 160) -> cell s6a_segs M (FA + 424) 8 (S + 120) ->
  cell s6a_segs M (FA + 408) 8 (S + 136) -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
  cell s6a_segs M (FA + 440) 8 (S + 168) -> cell s6a_segs M (FA + 56) 8 (S + 808) ->
  (forall x : word, FA + 0 <= bv_unsigned x < FA + 8 -> M x <> None) ->
  (forall x : word, FA + 336 <= bv_unsigned x < FA + 352 -> M x <> None) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw tab_C) M s6a_rom)
                (mkst R' (zw AddrA.f_inflate_table)
                      (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 0)) (Z_to_le_bytes 8 ((S + 160) / 2 ^ 3 + 2147450880)))
                                                              (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384)))
                                                      (zw (FA + 344)) (Z_to_le_bytes 8 ((S + 120) / 2 ^ 3 + 2147450880)))
                                              (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                                      (zw (FA + 336)) (Z_to_le_bytes 8 ((S + 136) / 2 ^ 3 + 2147450880)))
                              (zw (S + 136)) (Z_to_le_bytes 4 7)) s6a_rom)
    /\ getr R' 10 = zw 0 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw 19 /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw tab_T
    /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 15; 20; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S FN H9 H12 H24 HFA HFAa HS HSa DS AmS AmF HFN Zs C120 C424 C408 C400 C32 C440 C48 W8 W336 WS
    FpF FpS FpSs.
  unfold tab_C, tab_T. unfold SHB in H24.
  pose proof (shadow_of_range (S + 160) ltac:(lia)) as R144. pose proof (shadow_of_range (S + 120) ltac:(lia)) as R104.
  pose proof (shadow_of_range (S + 136) ltac:(lia)) as R120. pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132.
  rewrite shadow_of_div in R144, R104, R120, R132. unfold SHB in R144, R104, R120, R132.
  symexF_open s6a_segs itT_C 60%nat [true; true; true]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(9, EVar 32%nat); (24, EVar 33%nat); (25, ELit 2147450880)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^60);
     (39%nat, 2^48); (40%nat, 2^48)]
    NoRegions [FA; S + 1384; S + 160; S + 120; S + 136; AddrA.f_ib_in; (S + 148) / 2 ^ 3 + 2147450880; S + 168; S + 808]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xae0))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALLC" G end.
  rewrite (Z.add_0_r FA).
  exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-CALLC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
