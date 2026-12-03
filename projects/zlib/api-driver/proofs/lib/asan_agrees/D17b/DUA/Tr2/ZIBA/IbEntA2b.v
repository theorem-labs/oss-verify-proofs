(* reloc14 a166bb2e262e8c302b2af958adb9d1a5 *)
(*            (ZIB_A, the entry, part 2b,           ): inflateBack's entry from the test of next_in (+0x210) to the
   dispatch head (+0x37c), in four walks.
   zlib 1.4 (unit-d           , a re-walk: paths by                      on s1/dis, inflateBack = [a1115]):
   - B0 + 0x210 .. + 0x24c: have = next_in ? avail_in (under its shadow check) : 0, in s5; both paths store &window's
     shadow address to frame 304 and test its byte (the NULL path through + 0x26f8); a2 = &window (S + 88);
   - B1 + 0x24c .. + 0x2c0: frames 288 / 200 / 312 / 256 / 176 / 184 / 328 / 320, put = window in a2 (no spill),
     hold = bits = 0 (s11, s2), left = wsize (s3), frames 232 / 224 / 376 / 384 / 440, s8 = S + 1384;
   - B2 + 0x2c0 .. + 0x334: fifteen frame slots of state / strm addresses;
   - B3 + 0x334 .. + 0x378: frames 352 / 136 / 24 / 400 / 264 / 80, the head's shadow test of mode through frame 360,
     left to frame 392 (+ 0x374), to the dispatch pcb_disp.
   With IbEntA2's A1 .. A3 and IbEntA1's frame 432 these are the 49 slots of IbCtx6a.ib_fslots, each written once.
   Every store is a frame slot; each walk states its cells and agree_out over the exact slots it writes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA1 IbEntA2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pcb_b0 : Z := (addr! (AddrA.f_inflateBack + 0x24c)).   (* 1.3.1: + 0x234 *)
Definition pcb_b1 : Z := (addr! (AddrA.f_inflateBack + 0x2c0)).   (* 1.3.1: + 0x294 *)
Definition pcb_b2 : Z := (addr! (AddrA.f_inflateBack + 0x334)).   (* 1.3.1: + 0x314 *)

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*      (           's recipe, applied by           as helper under             ): TEXT-LOCAL symexF_open =
   E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins, Hvb, Hfb, Hsok, Hacc) are left OPEN; the
   main branch finishes in the same sentence. Goals after it: 1 sc, 2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal;
   closed LAST FIRST, one sentence each, with the branch tactics word for word. The engine is unchanged (    (1)). *)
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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

(** a store whose value is the cell's modulo 2 ^ 64 (a sign-extended constant) *)
Lemma cell_ws_mod : forall (M : word -> option byte) a b v' v, b = a -> v' mod 2 ^ 64 = v mod 2 ^ 64 ->
  0 <= a -> a + 8 <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes 8 v')) a 8 v.
Proof.
  intros M a b v' v -> E Ha Hw.
  replace (Z_to_le_bytes 8 v') with (Z_to_le_bytes 8 v).
  - apply cell_write_same; lia.
  - rewrite <- (SymExec.Z_to_le_bytes_mod 8 v), <- (SymExec.Z_to_le_bytes_mod 8 v').
    change (8 * Z.of_nat 8) with 64. rewrite E. reflexivity.
Qed.

Ltac b_cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_write_other; [b_cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia]
            | apply cell_ws; [lia | ent_vq | lia | lia]
            | apply cell_ws_mod; [lia | vm_compute; reflexivity | lia | lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
(* every leading conjunct of the form `getr R' k = _` *)
Local Ltac regs HR :=
  repeat (split; [lazymatch goal with |- getr _ ?k = _ =>
                  let A := fresh "A" in
                  symex_reg HR (k : reg) as A; rewrite A;
                  first [ reflexivity | f_equal; rewrite ?szwrap64_32_small, ?szwrap32_small by lia; lia
                        | match goal with |- ?G => idtac "REG-B" k G end; fail ]
                end|]).

Definition ibB0_C : cfg := CFG [] [] [] [pcb_b0] [].
Definition ibB1_C : cfg := CFG [] [] [] [pcb_b1] [].
Definition ibB2_C : cfg := CFG [] [] [] [pcb_b2] [].
Definition ibB3_C : cfg := CFG [] [] [] [pcb_disp] [].

(** B0: have, the one answer to next_in; &window's shadow address to frame 304 *)
Lemma ib_eb0 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S NIN NN : Z),
  getr R 9 = zw FA -> getr R 10 = zw (ZP + 8) -> getr R 11 = zw NIN -> getr R 17 = zw S -> getr R 25 = zw SHB ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  0 <= NIN < 2 ^ 63 -> 0 <= NN < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
  amem_rng FA 472 -> amem_rng ZP 112 -> amem_rng S 7176 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 -> (NIN <> 0 -> cell s6a_segs M (ZP + 8) 4 NN) ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 -> rng RNG S 7176 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_mid) M s6a_rom) (mkst R' (zw pcb_b0) M' s6a_rom)
    /\ getr R' 21 = zw (if NIN =? 0 then 0 else NN) /\ getr R' 12 = zw (S + 88)
    /\ (forall q, reg_in q [11; 12; 21]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 304) 8 (shadow_of (S + 88))
    /\ agree_out [(FA + 304, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S NIN NN H9 H10 H11 H17 H25 HFA HFA2 HZ HZ2 HS HS2 HNIN HNN DfS DfZ AmF AmZ AmS Z0 S0 CNN
    WF Rf Rz Rzs Rs Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. unfold SHB in *.
  unfold pcb_mid, pcb_b0. symex_pc_lit.
  destruct (Z.eq_dec NIN 0) as [N0 | N1].
  - subst NIN.
    symexF s6a_segs ibB0_C 30%nat [false; false] [RVal (ELit 0)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (11, ELit 0); (17, EVar 34%nat); (25, ELit 2147450880)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47)]
      NoRegions [FA; ZP + 8; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x210))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
    all: try (apply sh_lt64; lia).
    all: try ent_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B00" G end.
    exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B00" T end; fail]|].
    regs HR.
    split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
    clear HR Hfr.
    split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B00" G end; fail]|].
    split; [ent_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - pose proof (CNN N1) as C8.
    rewrite (proj2 (Z.eqb_neq NIN 0) N1).
    symexF s6a_segs ibB0_C 30%nat [true; true; true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (11, EVar 36%nat); (17, EVar 34%nat); (25, ELit 2147450880)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63)]
      NoRegions [FA; ZP + 8; S; NN; NIN] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x210))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
    all: try (apply (sh_apart_sub ZP 112 FA 472 _ _ _ AmZ AmF); lia).
    all: try (apply sh_lt64; lia).
    all: try ent_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B01" G end.
    exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B01" T end; fail]|].
    regs HR.
    split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
    clear HR Hfr.
    split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B01" G end; fail]|].
    split; [ent_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** B1: eight frame slots, put = window in a2, hold = bits = 0, left = wsize, five more frame slots, s8 = codes *)
Lemma ib_eb1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S OD OUT W ws : Z),
  getr R 9 = zw FA -> getr R 17 = zw S -> getr R 25 = zw SHB -> getr R 5 = zw (S + 76) -> getr R 16 = zw (ZP + 48) ->
  getr R 10 = zw (ZP + 8) -> getr R 12 = zw (S + 88) -> getr R 20 = zw OD -> getr R 18 = zw OUT ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  0 <= OD < 2 ^ 63 -> 0 <= OUT < 2 ^ 63 -> 0 <= W < 2 ^ 63 -> 0 < ws < 2 ^ 31 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> amem_rng FA 472 -> amem_rng S 7176 ->
  shz0 s6a_segs M S 7176 -> cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_b0) M s6a_rom) (mkst R' (zw pcb_b1) M' s6a_rom)
    /\ getr R' 27 = zw 0 /\ getr R' 18 = zw 0 /\ getr R' 19 = zw ws /\ getr R' 12 = zw W
    /\ getr R' 24 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 12; 18; 19; 24; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 288) 8 (S + 76) /\ cell s6a_segs M' (FA + 200) 8 (ZP + 48)
    /\ cell s6a_segs M' (FA + 312) 8 (S + 88) /\ cell s6a_segs M' (FA + 256) 8 (ZP + 8)
    /\ cell s6a_segs M' (FA + 176) 8 OD /\ cell s6a_segs M' (FA + 184) 8 OUT
    /\ cell s6a_segs M' (FA + 328) 8 (S + 72) /\ cell s6a_segs M' (FA + 320) 8 (shadow_of (S + 72))
    /\ cell s6a_segs M' (FA + 232) 8 (S + 148) /\ cell s6a_segs M' (FA + 224) 8 (S + 152)
    /\ cell s6a_segs M' (FA + 376) 8 (S + 144) /\ cell s6a_segs M' (FA + 384) 8 (S + 156)
    /\ cell s6a_segs M' (FA + 440) 8 (S + 168)
    /\ agree_out [(FA + 288, 8); (FA + 200, 8); (FA + 312, 8); (FA + 256, 8); (FA + 176, 8); (FA + 184, 8);
                  (FA + 328, 8); (FA + 320, 8); (FA + 232, 8); (FA + 224, 8); (FA + 376, 8); (FA + 384, 8);
                  (FA + 440, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S OD OUT W ws H9 H17 H25 H5 H16 H10 H12 H20 H18 HFA HFA2 HZ HZ2 HS HS2 HOD HOUT HW Hws DfS
    AmF AmS S0 CW Cws WF Rf Rs Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. unfold SHB in *.
  unfold pcb_b0, pcb_b1. symex_pc_lit.
  (*       the engine run in one sentence, its six obligations one sentence each, last first *)
  symexF_open s6a_segs ibB1_C 50%nat [true]
    [RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
    [(9, EVar 32%nat); (17, EVar 33%nat); (25, ELit 2147450880); (5, EVar 34%nat); (16, EVar 35%nat);
     (10, EVar 36%nat); (12, EVar 37%nat); (20, EVar 38%nat); (18, EVar 39%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 48); (35%nat, 2 ^ 48); (36%nat, 2 ^ 48); (37%nat, 2 ^ 48);
     (38%nat, 2 ^ 63); (39%nat, 2 ^ 63); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31)]
    NoRegions [FA; S; S + 76; ZP + 48; ZP + 8; S + 88; OD; OUT; W; ws] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x24c))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try sh_rd.
  all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply sh_lt64; lia).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B1" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B1" T end; fail]|].
  regs HR.
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr S0 CW Cws Rf Rs Rss.
  (*      (          for             ): the 13 cells in sentences of 3 (one `do 13` took 4.9 s u) *)
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B1" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B1" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B1" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B1" G end; fail]|]).
  do 1 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B1" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** B2: fifteen frame slots of state and z_stream addresses *)
Lemma ib_eb2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S : Z),
  getr R 9 = zw FA -> getr R 17 = zw S -> getr R 22 = zw ZP ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) -> rng RNG FA 472 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_b1) M s6a_rom) (mkst R' (zw pcb_b2) M' s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 128) 8 (S + 160) /\ cell s6a_segs M' (FA + 424) 8 (S + 120)
    /\ cell s6a_segs M' (FA + 408) 8 (S + 136) /\ cell s6a_segs M' (FA + 56) 8 (S + 808)
    /\ cell s6a_segs M' (FA + 8) 8 (S + 680) /\ cell s6a_segs M' (FA + 168) 8 (S + 128)
    /\ cell s6a_segs M' (FA + 120) 8 (S + 140) /\ cell s6a_segs M' (FA + 416) 8 (S + 108)
    /\ cell s6a_segs M' (FA + 40) 8 (S + 116) /\ cell s6a_segs M' (FA + 48) 8 (S + 112)
    /\ cell s6a_segs M' (FA + 152) 8 (ZP + 24) /\ cell s6a_segs M' (FA + 72) 8 (ZP + 32)
    /\ cell s6a_segs M' (FA + 144) 8 (S + 96) /\ cell s6a_segs M' (FA + 16) 8 S
    /\ cell s6a_segs M' (FA + 160) 8 (S + 104)
    /\ agree_out [(FA + 128, 8); (FA + 424, 8); (FA + 408, 8); (FA + 56, 8); (FA + 8, 8); (FA + 168, 8);
                  (FA + 120, 8); (FA + 416, 8); (FA + 40, 8); (FA + 48, 8); (FA + 152, 8); (FA + 72, 8);
                  (FA + 144, 8); (FA + 16, 8); (FA + 160, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S H9 H17 H22 HFA HFA2 HZ HZ2 HS HS2 WF Rf.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcb_b1, pcb_b2. symex_pc_lit.
  symexF s6a_segs ibB2_C 40%nat (@nil bool) (@nil (option expr))
    [(9, EVar 32%nat); (17, EVar 33%nat); (22, EVar 34%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47)]
    NoRegions [FA; S; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2c0))) M s6a_rom) R' HR Hfr Hms.
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B2" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B2" T end; fail]|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr Rf.
  (*      (          for             ): the 15 cells in sentences of 3 (one `do 15` took 3.8 s u) *)
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B2" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B2" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B2" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B2" G end; fail]|]).
  do 3 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B2" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** B3: the last six frame slots, the head's shadow test of mode, left to frame 392, the dispatch *)
Lemma ib_eb3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S ws : Z),
  getr R 9 = zw FA -> getr R 26 = zw AddrA.f_ib_in -> getr R 22 = zw ZP -> getr R 24 = zw (S + 1384) ->
  getr R 19 = zw ws ->
  AddrA.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  0 < ws < 2 ^ 31 -> (S + 7176 <= FA \/ FA + 472 <= S) -> amem_rng FA 472 -> amem_rng S 7176 ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> shz0 s6a_segs M S 7176 ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) -> rng RNG FA 472 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_b2) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 352) 8 (- TYPE) /\ cell s6a_segs M' (FA + 136) 8 65535
    /\ cell s6a_segs M' (FA + 24) 8 STORED /\ cell s6a_segs M' (FA + 400) 8 AddrA.f_ib_in
    /\ cell s6a_segs M' (FA + 264) 8 ZP /\ cell s6a_segs M' (FA + 80) 8 (S + 1384)
    /\ cell s6a_segs M' (FA + 392) 8 ws
    /\ agree_out [(FA + 352, 8); (FA + 136, 8); (FA + 24, 8); (FA + 400, 8); (FA + 264, 8); (FA + 80, 8);
                  (FA + 392, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S ws H9 H26 H22 H24 H19 HFA HFA2 HZ HZ2 HS HS2 Hws DfS AmF AmS C360 S0 WF Rf Rss.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div in *. unfold SHB in *.
  assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold pcb_b2, pcb_disp, TYPE, STORED. symex_pc_lit.
  symexF s6a_segs ibB3_C 40%nat [true] [RVal (EVar 37%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (26, ELit AddrA.f_ib_in); (22, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 48); (35%nat, 2 ^ 31); (37%nat, 2 ^ 48)]
    NoRegions [FA; ZP; S + 1384; ws; S; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x334))) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd.
  all: try (lazymatch goal with
            | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
                replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia
            end; apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply sh_lt64; lia).
  all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-B3" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B3" T end; fail]|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr Rf.
  do 7 (split; [first [b_cthru | match goal with |- ?G => idtac "CELL-B3" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
