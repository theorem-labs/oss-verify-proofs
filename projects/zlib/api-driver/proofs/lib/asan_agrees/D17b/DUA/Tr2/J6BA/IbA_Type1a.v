(* ZIB_A, arm group Type (g-residue,           ): the TYPE arm's machine walks on the dsl ASan image (            head
   +0x3dc; last <> 0: BYTEBITS, mode = DONE (+0x400 .. +0x42c); last = 0: +0x934, NEEDBITS(3) as one PULLBYTE (bits <= 2),
   last = BITS(1) stored, BITS(2) after the drop switched: STORED (+0x9c0 -> +0x1320), fixed (+0x9c4 .. +0xa54: the
   four table cells, mode = LEN), TABLE (+0xa98), BAD (+0x12f8: msg, mode = BAD); the join +0x1320 stores the mode,
   DROPBITS(3) and goes back to the head). Every state field is reached through a frame slot, with its shadow byte
   checked first (frame 200 / 368 / ..). The model lemmas are J6B/IbA_Type's (in J6BP/IbA_Typep), image-free. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.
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

Definition ity_C : cfg := CFG [] [] [] [pcb_disp] [].

(** last <> 0: BYTEBITS, mode = DONE, back to the head. zlib 1.4 (unit-d           ): the arm loads left from the
    frame into s3 (`ld s3,392(s1)` at + 0x3d8), the jump goes to + 0x364, which checks mode's shadow byte again and
    spills s3 back to FA + 392 before pcb_disp (+ 0x378); in_desc is not loaded *)
Lemma type_last_regs : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits l left : Z),
  getr R 9 = zw FA -> getr R 27 = zw hold -> getr R 18 = zw bits ->
  0 < FA < 2 ^ 59 -> FA mod 32 = 0 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 64 -> 0 < l < 2 ^ 31 -> 0 <= left < 2 ^ 63 ->
  (S + 12 <= FA \/ FA + 472 <= S + 8) ->
  cell s6a_segs M (FA + 208) 8 (shadow_of (S + 12)) -> cell s6a_segs M (shadow_of (S + 12)) 1 0 ->
  cell s6a_segs M (FA + 216) 8 (S + 12) -> cell s6a_segs M (S + 12) 4 l -> cell s6a_segs M (FA + 392) 8 left ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 272) 8 BAD -> cell s6a_segs M (FA + 368) 8 (S + 8) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> LayoutA.amem_rng S 7176 ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom)
                (mkst R' (zw pcb_disp)
                   (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 DONE)) (zw (FA + 392)) (Z_to_le_bytes 8 left))
                   s6a_rom)
    /\ getr R' 27 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 18 = zw (bits - Z.land bits 7)
    /\ getr R' 19 = zw left
    /\ (forall q, reg_in q [10; 11; 18; 19; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S hold bits l left H9 H26 H18 HFA HFAa HS HSa Hh Hb Hl Hlf DS
    C200 Sh12 C208 Cl C400 C368 Sh8 Cbad C376 WS WF AmS Rf Rs Rsh.
  pose proof (shadow_of_range (S + 12) ltac:(lia)) as R12. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  unfold SHB in R12, R8.
  unfold pcb_arm, pcb_disp. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  unfold BAD in Cbad.
  symexF_open s6a_segs ity_C 40%nat [true; false; true; true]
    [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 36%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 41%nat); RVal (EVar 40%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^60); (38%nat, 2^60);
     (39%nat, 2^63); (40%nat, 2^60); (41%nat, 2^60)]
    NoRegions [FA; hold; bits; 0; l; shadow_of (S + 12); S + 12; left; shadow_of (S + 8); S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x3c0))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LAST" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  exists R'. split; [unfold DONE; symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LAST" T end; fail]|].
  split.
  { symex_reg HR (27%bv : reg) as A. rewrite A, zalu_srl_small by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia).
    f_equal. rewrite L7, Z.shiftr_div_pow2 by (pose proof (Z.mod_pos_bound bits (2 ^ 3)); lia). reflexivity. }
  split.
  { symex_reg HR (18%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** last = 0: on to NEEDBITS(3) at +0x934 (s6 = left from the frame, s9 = in_desc) *)
Definition ty_nb : Z := (addr! (AddrA.f_inflateBack + 0x938)).
Definition ityN_C : cfg := CFG [] [] [] [ty_nb] [].

(* zlib 1.4 (unit-d           ): s3 = left from the frame (+ 0x3d8), last = 0 jumps to + 0x938; in_desc is not loaded
   (in() takes it from frame 432 at its call) *)
Lemma type_pre0 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S left : Z),
  getr R 9 = zw FA ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> 0 <= left < 2 ^ 63 ->
  cell s6a_segs M (FA + 208) 8 (shadow_of (S + 12)) -> cell s6a_segs M (shadow_of (S + 12)) 1 0 ->
  cell s6a_segs M (FA + 216) 8 (S + 12) -> cell s6a_segs M (S + 12) 4 0 -> cell s6a_segs M (FA + 392) 8 left ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pcb_arm TYPE)) M s6a_rom) (mkst R' (zw ty_nb) M s6a_rom)
    /\ getr R' 19 = zw left
    /\ (forall q, reg_in q [10; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S left H9 HFA HS Hlf C200 Sh12 C208 Cl C400 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 12) ltac:(lia)) as R12. unfold SHB in R12.
  unfold pcb_arm, ty_nb. cbn [Z.eqb Pos.eqb TYPE]. symex_pc_lit.
  symexF_open s6a_segs ityN_C 20%nat [true; true]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
    [(9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63)]
    NoRegions [FA; 0; shadow_of (S + 12); S + 12; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x3c0))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PRE0" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the switch (bits >= 3). zlib 1.4 (unit-d           ), read off                                   ty_sw = + 0x998
    (`mv s6,a2`: put kept in s6 across the case), last's shadow byte, `last = hold & 1` stored, type = (hold >> 1) & 3
    (`sll 61; srl 62`), `blt 1,type` to + 0xa24 (TABLE, or BAD at + 0xd14 with strm->msg), else STORED's value from
    frame 24 and `beqz type` to the join, else (fixed) `ld a0,16(s1)` = S, `jal inflate_fixed` (ra + 0x9d8), LEN; the
    join + 0xd3c (mode's shadow byte, mode stored, `srl s11,s11,3`, `addw s2,s2,-3`, `mv a2,s6`, `ld s6,264(s1)`), and
    `j + 0x364`: the head checks mode's shadow byte again and spills s3 = left to FA + 392 before pcb_disp *)
Definition ty_sw : Z := (addr! (AddrA.f_inflateBack + 0x998)).
Definition ty_fr : Z := (addr! (AddrA.f_inflateBack + 0x9d8)).
Definition ityF_C : cfg := CFG [] [] [] [AddrA.f_inflate_fixed] [].
Definition ityR_C : cfg := CFG [] [] [] [pcb_disp] [].

(* BITS(2) after DROPBITS(1), as the machine computes it (sll 61; srl 62), and symex's normal form of it *)
Lemma bits12b : forall h, 0 <= h -> h mod 2 ^ 3 / 2 ^ 1 = (h / 2) mod 4.
Proof. intros h Hh. Z.div_mod_to_equations. nia. Qed.

(** the memory at the switch's end, before the head's spill: last, the case's stores, the mode *)
Definition ty_mem (M : word -> option byte) (FA S hold mode left : Z) : word -> option byte :=
  wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (S + 8)) (Z_to_le_bytes 4 mode))
         (zw (FA + 392)) (Z_to_le_bytes 8 left).

Section Sw.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP hold bits P left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H12 : getr R 12 = zw P.
  Hypothesis H19 : getr R 19 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 59.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 59.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 3 <= bits < 64.
  Hypothesis HP : 0 <= P < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 63.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis C200 : cell s6a_segs M (FA + 208) 8 (shadow_of (S + 12)).
  Hypothesis Sh12 : cell s6a_segs M (shadow_of (S + 12)) 1 0.
  Hypothesis C208 : cell s6a_segs M (FA + 216) 8 (S + 12).
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)).
  Hypothesis Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0.
  Hypothesis C376 : cell s6a_segs M (FA + 368) 8 (S + 8).
  Hypothesis C264 : cell s6a_segs M (FA + 264) 8 ZP.
  Hypothesis WS : forall x : word, S + 8 <= bv_unsigned x < S + 16 -> M x <> None.
  Hypothesis WF : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shadow_of_range (S + 12) ltac:(lia)) as R12; pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 12) AmS AmS ltac:(lia)) as A12;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8;
    unfold SHB in R12, R8; unfold pcb_disp, ty_sw, ty_mem.

  Lemma type_sw_stored : (hold / 2) mod 4 = 0 -> cell s6a_segs M (FA + 24) 8 STORED ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom) (mkst R' (zw pcb_disp) (ty_mem M FA S hold STORED left) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 12 = zw P /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 11; 12; 18; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H12 H19 HFA HS HSa HZ Hh Hb HP Hl DS AmS C200 Sh12 C208 C368 Sh8 C376 C264 WS WF Rf Rs Rsh.
    intros Ht Cst. pre. unfold STORED in Cst.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 0) by (rewrite bits12b by lia; exact Ht).
    symexF_open s6a_segs ityR_C 50%nat [true; false; true; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 16193); RVal (EVar 38%nat); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat); (19, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^60);
       (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^63)]
      NoRegions [FA; hold; bits; P; shadow_of (S + 12); S + 12; shadow_of (S + 8); S + 8; ZP; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x998))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SW-ST" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SW-ST" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite zalu_srl_small by lia;
                                                                 rewrite Z.shiftr_div_pow2 by lia; reflexivity
                                                               | reflexivity]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_sw_table : (hold / 2) mod 4 = 2 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom) (mkst R' (zw pcb_disp) (ty_mem M FA S hold TABLE left) s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 12 = zw P /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 11; 12; 18; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H12 H19 HFA HS HSa HZ Hh Hb HP Hl DS AmS C200 Sh12 C208 C368 Sh8 C376 C264 WS WF Rf Rs Rsh.
    intros Ht. pre.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 2) by (rewrite bits12b by lia; exact Ht).
    symexF_open s6a_segs ityR_C 50%nat [true; true; false; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
       RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat); (19, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^60);
       (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^63)]
      NoRegions [FA; hold; bits; P; shadow_of (S + 12); S + 12; shadow_of (S + 8); S + 8; ZP; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x998))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SW-TAB" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SW-TAB" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite zalu_srl_small by lia;
                                                                 rewrite Z.shiftr_div_pow2 by lia; reflexivity
                                                               | reflexivity]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  Lemma type_sw_bad : (hold / 2) mod 4 = 3 ->
    ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) -> cell s6a_segs M (shadow_of (ZP + 48)) 1 0 ->
    cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom)
                  (mkst R' (zw pcb_disp)
                        (wbytes (wbytes (wbytes (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) (zw (ZP + 48))
                                                (Z_to_le_bytes 8 AddrA.d_infback____str__1))
                                        (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                                (zw (FA + 392)) (Z_to_le_bytes 8 left))
                        s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 12 = zw P /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 11; 12; 18; 22; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H12 H19 HFA HS HSa HZ Hh Hb HP Hl DS AmS C200 Sh12 C208 C368 Sh8 C376 C264 WS WF Rf Rs Rsh.
    intros Ht HZa DZS DZF AmZ Rz Rzsh C184 ShZ C192 WZ. pre.
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ. unfold SHB in RZ.
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 3) by (rewrite bits12b by lia; exact Ht).
    unfold BAD.
    symexF_open s6a_segs ityR_C 60%nat [true; true; true; true; true; true]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat);
       RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat); (19, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^60);
       (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^63); (42%nat, 2^60); (43%nat, 2^60)]
      NoRegions [FA; hold; bits; P; shadow_of (S + 12); S + 12; shadow_of (S + 8); S + 8; ZP; left;
                 shadow_of (ZP + 48); ZP + 48]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x998))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SW-BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SW-BAD" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite zalu_srl_small by lia;
                                                                 rewrite Z.shiftr_div_pow2 by lia; reflexivity
                                                               | reflexivity]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** the fixed case, leg 1: from the switch to inflate_fixed's entry (a0 = S from frame 16, ra = ty_fr) *)
  Lemma type_sw_fixed_call : (hold / 2) mod 4 = 1 -> cell s6a_segs M (FA + 24) 8 STORED ->
    cell s6a_segs M (FA + 16) 8 S ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ty_sw) M s6a_rom)
                  (mkst R' (zw AddrA.f_inflate_fixed) (wbytes M (zw (S + 12)) (Z_to_le_bytes 4 (hold mod 2))) s6a_rom)
      /\ getr R' 10 = zw S /\ getr R' 1 = zw ty_fr /\ getr R' 22 = zw P
      /\ (forall q, reg_in q [1; 10; 11; 12; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H18 H12 H19 HFA HS HSa HZ Hh Hb HP Hl DS AmS C200 Sh12 C208 C368 Sh8 C376 C264 WS WF Rf Rs Rsh.
    intros Ht Cst C16. pre. unfold STORED in Cst. unfold ty_fr.
    assert (Ht' : hold mod 2 ^ 3 / 2 ^ 1 = 1) by (rewrite bits12b by lia; exact Ht).
    symexF_open s6a_segs ityF_C 30%nat [true; false; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 16193); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (12, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (36%nat, 2^60); (37%nat, 2^60); (42%nat, 2^59)]
      NoRegions [FA; hold; bits; P; shadow_of (S + 12); S + 12; 0; 0; 0; 0; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x998))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SW-FC" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SW-FC" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Sw.

(** the fixed case, leg 3: from inflate_fixed's return (ty_fr) to pcb_disp: mode = LEN, the join, the head's spill *)
Lemma type_sw_fixed_ret : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP hold bits P left : Z),
  getr R 9 = zw FA -> getr R 27 = zw hold -> getr R 18 = zw bits -> getr R 22 = zw P -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> 0 < ZP < 2 ^ 59 -> 0 <= hold < 2 ^ 64 -> 3 <= bits < 64 ->
  0 <= P < 2 ^ 63 -> 0 <= left < 2 ^ 63 -> (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 264) 8 ZP ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_fr) M s6a_rom)
                (mkst R' (zw pcb_disp)
                   (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 LEN)) (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 27 = zw (hold / 2 ^ 3) /\ getr R' 18 = zw (bits - 3) /\ getr R' 12 = zw P /\ getr R' 22 = zw ZP
    /\ (forall q, reg_in q [10; 11; 12; 18; 22; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP hold bits P left H9 H26 H18 H22 H19 HFA HS HZ Hh Hb HP Hl DS AmS C368 Sh8 C376 C264 WS WF Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  unfold SHB in R8. unfold pcb_disp, ty_fr, LEN.
  symexF_open s6a_segs ityR_C 30%nat [true; true]
    [RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 38%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (27, EVar 33%nat); (18, EVar 34%nat); (22, EVar 35%nat); (19, EVar 41%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 2^63); (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60);
     (41%nat, 2^63)]
    NoRegions [FA; hold; bits; P; 0; 0; shadow_of (S + 8); S + 8; ZP; left] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x9d8))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SW-FR" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-SW-FR" T end; fail]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite zalu_srl_small by lia;
                                                                rewrite Z.shiftr_div_pow2 by lia; reflexivity
                                                              | reflexivity]|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
