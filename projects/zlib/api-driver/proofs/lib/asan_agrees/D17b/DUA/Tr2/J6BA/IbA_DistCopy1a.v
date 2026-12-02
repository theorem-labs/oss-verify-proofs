(* ZIB_A, arm group LEN (g-residue,           ): MATCH's copy loop on the dsl ASan image, a trip's head to the byte
   loop (infback.c [:563-581]), in the footprint form. The ASan build keeps put in s6 during a trip and left in frame
   400; at the dispatch and at the trip's head s6 is left, a1 is put (frame 288):
   - dk_enter: from dist_M (+0x2060): a1 := put (frame 288), to the trip's head dk_H (+0x2064);
   - dk_go: left != 0: frame 400 := left, s6 := put, to the room path dk_T (+0x20cc);
   - dk_room: left = 0 (ROOM): frame 400 := 0, then behind the shadow checks of &window / &wsize / &whave (frames 264 /
     320 / 304): s6 = put := window, whave := wsize, frame 400 := wsize (left), out(out_desc (frame 160), window,
     wsize) through frame 296, ra = dk_OR (+0x20c8);
   - dk_or_stop / dk_or_go: from dk_OR: out() refused: ret = Z_BUF_ERROR in s3 / s6, to inf_leave (+0x2768); out()
     took the window: on to dk_T;
   - dk_pathA / dk_pathB: from dk_T behind the shadow checks of &wsize / &offset / &length (frames 320 / 336 / 344):
     when wsize - offset < left (path A) a2 = wsize - offset (from = put + a2) and copy = min(left - (wsize - offset),
     length), else (path B) a2 = - offset and copy = min(left, length); length := length - copy, a0 = put,
     a3 = a4 = copy, to the byte loop dk_L (+0x2160). *)
(* zlib 1.4 (G, subagent of           ,           ), what holds NOW where the comment above differs: dist_M = + 0x2018
   (IbA_DistFar1a), dk_H = + 0x201c, dk_OR = + 0x207c, dk_T = + 0x2080, dk_L = + 0x210c, inf_leave = + 0x2764.
   put's spill is frame 296 and dk_enter loads it into a2; at dk_H s3 = left and a2 = put; a trip keeps put in s3 and
   left in frame 392. ROOM reads frames 304 / 320 / 280 (shadows), 312 (&window), 328 (&wsize), 288 (&whave), 176
   (out_desc), 184 (out). From dk_T the shadow of &length is read through s4 (x20), not through a frame slot;
   &offset's shadow address is in frame 336, &offset in frame 48, &length in frame 416. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistFar1a.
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

(* the branch conditions come as nested wraps of `sltu` / `negw` / `and` results (as on P, IbA_DistCopy1p) *)
Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side_step_in H :=
  first [ match type of H with context [szwrap 32 ?x] => rewrite (szwrap32_small x) in H by lia end
        | match type of H with context [szwrap 64 ?x] => rewrite (szwrap64_small x) in H by lia end
        | match type of H with context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) in H by lia end
        | match type of H with context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) in H by lia end
        | match type of H with context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) in H by lia | rewrite (proj2 (Z.ltb_ge a b)) in H by lia] end
        | rewrite Z.sub_0_l in H
        | rewrite Z.sub_0_r in H
        | rewrite Z.land_m1_l in H
        | rewrite Z.land_0_l in H ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; repeat side_step_in Hms;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; repeat side_step; lia].

Definition dk_H : Z := (addr! (AddrA.f_inflateBack + 0x201c)).    (* a trip's head: s6 = left, a1 = put *)
Definition dk_T : Z := (addr! (AddrA.f_inflateBack + 0x2080)).    (* room in the window: s6 = put *)
Definition dk_OR : Z := (addr! (AddrA.f_inflateBack + 0x207c)).   (* out()'s return in ROOM *)
Definition dk_L : Z := (addr! (AddrA.f_inflateBack + 0x210c)).    (* the byte loop's head *)
Definition dkH_C : cfg := CFG [] [] [] [dk_H] [].
Definition dkT_C : cfg := CFG [] [] [] [dk_T] [].
Definition dkU_C : cfg := CFG [] [] [] [AddrA.f_ib_out] [].
Definition dkV_C : cfg := CFG [] [] [] [pcb_leave] [].
Definition dkL_C : cfg := CFG [] [] [] [dk_L] [].

Lemma dk_OR_ret : ret_ok (zw dk_OR).
Proof. unfold dk_OR, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma dk_enter : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA PUT : Z),
  getr R 9 = zw FA -> 0 < FA < 2 ^ 59 -> 0 <= PUT < 2 ^ 63 -> cell s6a_segs M (FA + 296) 8 PUT -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dist_M) M s6a_rom) (mkst R' (zw dk_H) M s6a_rom)
    /\ getr R' 12 = zw PUT /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA PUT H9 HFA HP C288 Rf. unfold dist_M, dk_H. symex_pc_lit.
  symexF_open s6a_segs dkH_C 5%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^63)] NoRegions [FA; PUT] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2018))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKE" G end.
  exists R'. split; [hms Hms|]. split; [regv HR (12%bv : reg) | fr_done Hfr].
Qed.

(** left != 0: frame 400 := left, s6 := put *)
Lemma dk_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA PUT left : Z),
  getr R 9 = zw FA -> getr R 12 = zw PUT -> getr R 19 = zw left -> 0 < FA < 2 ^ 59 -> 0 <= PUT < 2 ^ 63 ->
  0 < left < 2 ^ 31 -> (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dk_H) M s6a_rom)
                (mkst R' (zw dk_T) (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 19 = zw PUT /\ getr R' 10 = zw left /\ (forall q, reg_in q [10; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA PUT left H9 H11 H22 HFA HP Hl W400 Rf. unfold dk_H, dk_T. symex_pc_lit.
  symexF_open s6a_segs dkT_C 8%nat [true] (@nil (option expr)) [(9, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^31)] NoRegions [FA; PUT; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x201c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKG" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (19%bv : reg)|]. split; [regv HR (10%bv : reg) | fr_done Hfr].
Qed.

(** left = 0: ROOM's flush *)
Lemma dk_room : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S PUT W ws OD : Z),
  getr R 9 = zw FA -> getr R 12 = zw PUT -> getr R 19 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= PUT < 2 ^ 63 -> 0 <= W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= OD < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 304) 8 (shadow_of (S + 88)) -> cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) ->
  cell s6a_segs M (FA + 280) 8 (shadow_of (S + 76)) -> cell s6a_segs M (FA + 312) 8 (S + 88) ->
  cell s6a_segs M (FA + 328) 8 (S + 72) -> cell s6a_segs M (FA + 288) 8 (S + 76) ->
  cell s6a_segs M (FA + 176) 8 OD -> cell s6a_segs M (FA + 184) 8 AddrA.f_ib_out ->
  cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dk_H) M s6a_rom)
                (mkst R' (zw AddrA.f_ib_out)
                   (wbytes (wbytes (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 0)) (zw (S + 76)) (Z_to_le_bytes 4 ws))
                           (zw (FA + 392)) (Z_to_le_bytes 8 ws)) s6a_rom)
    /\ getr R' 10 = zw OD /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw dk_OR
    /\ getr R' 19 = zw W
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S PUT W ws OD H9 H11 H22 HFA HS HSa HP HW Hws HOD DS AmS AmF ZS C264 C320 C304 C272 C328 C280
    C160 C296 CW Cws W64 W400 Rf Rs Rsh.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 88) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh72.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 76) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh64.
  pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
  pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 88) AmS AmS ltac:(lia)) as A72.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 76) AmS AmS ltac:(lia)) as A64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 76) AmS AmF ltac:(lia)) as F64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 88) AmS AmF ltac:(lia)) as F72.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 72) AmS AmF ltac:(lia)) as F60.
  unfold dk_H, dk_OR. symex_pc_lit.
  symexF_open s6a_segs dkU_C 40%nat [false; false; false; false]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit AddrA.f_ib_out)]
    [(9, EVar 32%nat); (12, EVar 33%nat); (19, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^63);
     (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^63)]
    NoRegions [FA; PUT; shadow_of (S + 88); shadow_of (S + 72); S + 88; W; shadow_of (S + 76); S + 72; ws; S + 76; OD]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x201c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKR" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (1%bv : reg)|]. split; [regv HR (19%bv : reg) | fr_done Hfr].
Qed.

(** out() refused: ret = Z_BUF_ERROR, to inf_leave *)
Lemma dk_or_stop : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  getr R 10 = zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dk_OR) M s6a_rom) (mkst R' (zw pcb_leave) M s6a_rom)
    /\ getr R' 19 = zw (-5) /\ getr R' 24 = zw (-5)
    /\ (forall q, reg_in q [24; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hr. unfold dk_OR, pcb_leave. symex_pc_lit.
  symexF_open s6a_segs dkV_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat)]
    [(32%nat, 2^64)] NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x207c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKS" G end.
  exists R'. split; [hms Hms|].
  split; [regv HR (19%bv : reg)|]. split; [regv HR (24%bv : reg) | fr_done Hfr].
Qed.

(** out() took the window: on to the room path *)
Lemma dk_or_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw dk_OR) M s6a_rom) (mkst R' (zw dk_T) M s6a_rom)
    /\ (forall q, reg_in q []%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold dk_OR, dk_T. symex_pc_lit.
  symexF_open s6a_segs dkT_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)]
    (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x207c))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKO" G end.
  exists R'. split; [hms Hms | fr_done Hfr].
Qed.

Section Path.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S PUT ws off len left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H22 : getr R 19 = zw PUT.
  Hypothesis H20 : getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HP : 0 <= PUT < 2 ^ 47.
  Hypothesis Hws : 0 < ws < 2 ^ 31.
  Hypothesis Hoff : 0 <= off <= ws.
  Hypothesis Hl : 0 < left < 2 ^ 31.
  Hypothesis Hlen : 0 < len < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C320 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)).
  Hypothesis C336 : cell s6a_segs M (FA + 336) 8 ((S + 112) / 2 ^ 3 + 2147450880).
  Hypothesis C328 : cell s6a_segs M (FA + 328) 8 (S + 72).
  Hypothesis C40 : cell s6a_segs M (FA + 48) 8 (S + 112).
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 (S + 108).
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis Cws : cell s6a_segs M (S + 72) 4 ws.
  Hypothesis Coff : cell s6a_segs M (S + 112) 4 off.
  Hypothesis Clen : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60;
    pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60; unfold SHB in R60;
    assert (B96 : 0 <= (S + 112) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 108) AmS AmF ltac:(lia)) as F92;
    unfold dk_T, dk_L; symex_pc_lit.
  Local Tactic Notation "walk" constr(A) constr(K) ident(R') ident(HR) ident(Hfr) ident(Hms) :=
    symexF_open s6a_segs dkL_C 40%nat [false; false; A; false; K; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 42%nat); RVal (EVar 43%nat)]
      [(9, EVar 32%nat); (19, EVar 33%nat); (20, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31);
       (38%nat, 2^60); (39%nat, 2^31); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^31)]
      NoRegions [FA; PUT; shadow_of (S + 72); (S + 112) / 2 ^ 3 + 2147450880; S + 72; ws; S + 112; off; left;
                 (S + 108) / 2 ^ 3 + 2147450880; S + 108; len]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2080))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac tail :=
    try sh_rd; try sh_sep; try side;
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  (** path A: wsize - offset < left: a2 = wsize - offset, copy = min(left - (wsize - offset), length) *)
  Lemma dk_pathA : ws - off < left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dk_T) M s6a_rom)
                  (mkst R' (zw dk_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min (left - (ws - off)) len)))
                        s6a_rom)
      /\ getr R' 10 = zw PUT /\ getr R' 12 = zw (ws - off) /\ getr R' 13 = zw (Z.min (left - (ws - off)) len)
      /\ getr R' 14 = zw (Z.min (left - (ws - off)) len)
      /\ (forall q, reg_in q [10; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H22 H20 HFA HS HSa HP Hws Hoff Hl Hlen DS AmS AmF ZS C320 C336 C328 C40 C416 C400 Cws Coff Clen W92
              Rf Rs Rsh.
    intros Lt. pre.
    destruct (Z_lt_le_dec (left - (ws - off)) len) as [K | K].
    2: rewrite (Z.min_r (left - (ws - off)) len) by lia; walk true false R' HR Hfr Hms.
    7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
    1: rewrite (Z.min_l (left - (ws - off)) len) by lia; walk true true R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: tail.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKA" G end.
    all: exists R'; split; [first [hms Hms | rewrite Z.sub_diag; hms Hms]|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]); (split; [regv HR (13%bv : reg)|]);
         (split; [regv HR (14%bv : reg) | fr_done Hfr]).
  Qed.

  (** path B: wsize - offset >= left: a2 = - offset, copy = min(left, length) *)
  Lemma dk_pathB : left <= ws - off ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dk_T) M s6a_rom)
                  (mkst R' (zw dk_L) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len - Z.min left len))) s6a_rom)
      /\ getr R' 10 = zw PUT /\ getr R' 12 = zw (- off) /\ getr R' 13 = zw (Z.min left len)
      /\ getr R' 14 = zw (Z.min left len)
      /\ (forall q, reg_in q [10; 11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H22 H20 HFA HS HSa HP Hws Hoff Hl Hlen DS AmS AmF ZS C320 C336 C328 C40 C416 C400 Cws Coff Clen W92
              Rf Rs Rsh.
    intros Ge. pre.
    destruct (Z_lt_le_dec left len) as [K | K].
    2: rewrite (Z.min_r left len) by lia; walk false false R' HR Hfr Hms.
    7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
    1: rewrite (Z.min_l left len) by lia; walk false true R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: tail.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DKB" G end.
    all: exists R'; split; [first [hms Hms | rewrite Z.sub_diag; hms Hms]|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]); (split; [regv HR (13%bv : reg)|]);
         (split; [regv HR (14%bv : reg) | fr_done Hfr]).
  Qed.
End Path.
End FXG.
