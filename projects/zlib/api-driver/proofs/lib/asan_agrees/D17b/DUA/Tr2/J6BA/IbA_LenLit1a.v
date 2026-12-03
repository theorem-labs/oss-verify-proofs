(* ZIB_A, arm group LEN (g-residue,           ): what LEN does with a symbol that is not a length, on the dsl ASan image
   (the ASan twins of J6BP/IbA_LenLit1p's ll_eob / ll_bad), in the footprint form, from the op dispatch ls_E (+0x1974;
   a0 = op, s6 = left, s9 = val):
   - ll_eob: op & 32 (end of block): s9 = in_desc (frame 392), mode := TYPE (frame 56) behind the shadow check of
     &mode (frame 368), to the dispatch;
   - ll_bad: op & 64 (invalid code): strm->msg := "invalid literal/length code" (.str.9) behind the shadow check of
     &msg (frame 184 / 192), the shadow check of &mode, then +0x370: mode := BAD (frame 256), to the dispatch.
   zlib 1.4 (unit-d           , paths by                      from ls_E = + 0x1928: FTFT and FFTFTT): the dispatch
   at ls_E first reloads s6 (frame 264 = ZP), a2 (frame 296 = W + put) and s10 (frame 400 = in()); then
   - ll_eob (+ 0x1ac0): mode := TYPE (frame 64) behind the shadow check of &mode (frame 360 / 368), `j + 0x364`;
   - ll_bad (+ 0x1adc): strm->msg := .str.9 behind the shadow check of &msg (frame 192 / 200), the shadow check of
     &mode, then + 0x2008: mode := BAD (frame 272), `j + 0x364`;
   and the head from + 0x364: the shadow byte of mode again, `sd s3,392(s1)` (left to FA + 392) at + 0x374, the
   dispatch pcb_disp = + 0x378. No s9 load any more (s9 = SHB at 1.4); CP's frame cell is not read. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_DistPre IbA_LenFast2a IbA_LenSym2a.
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

Local Ltac lia_hd :=
  first [ lia_k
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia_k end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia_k end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
(* the op's bit tests *)
Local Ltac bits_side :=
  lazymatch goal with
  | |- Z.land ?o 32 <> 0 => assumption
  | |- Z.land ?o 32 = 0 => assumption
  | |- Z.land ?o 64 <> 0 => assumption
  | |- _ => idtac
  end.

(* llD_C (the dispatch as the stop) lives in IbA_DistPre since the Dist cut (G's edition 3, word for word) *)

(** the end of the block: mode := TYPE, to the dispatch *)
Lemma ll_eob : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW op left : Z),
  getr R 9 = zw FA -> getr R 10 = zw op -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> 0 <= PW < 2 ^ 63 -> 0 <= left < 2 ^ 31 ->
  0 < op < 256 -> Z.land op 32 <> 0 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PW -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 64) 8 TYPE ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) (zw (FA + 392))
                                              (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 22 = zw ZP /\ getr R' 12 = zw PW /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [10; 11; 12; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP PW op left H9 H10 H19 HFA HS HSa HZ HPW Hl Hop H32 DS AmS AmF C264 C296 C400 C360 Sh8 C368
    C64 W8 W392 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  unfold ls_E, pcb_disp, TYPE in *. symex_pc_lit.
  symexF_open s6a_segs llD_C 30%nat [false; true; false; true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
     RVal (EVar 39%nat); RVal (ELit 16191); RVal (ELit 0)]
    [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60); (38%nat, 2^60);
     (39%nat, 2^60)]
    NoRegions [FA; op; left; ZP; PW; AddrA.f_ib_in; shadow_of (S + 8); S + 8] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try bits_side.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LEB" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.

(** an invalid code: strm->msg, mode := BAD, to the dispatch *)
Lemma ll_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PW op left : Z),
  getr R 9 = zw FA -> getr R 10 = zw op -> getr R 19 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 ->
  0 < ZP < 2 ^ 47 -> ZP mod 8 = 0 -> 0 <= PW < 2 ^ 63 -> 0 <= left < 2 ^ 31 ->
  0 < op < 256 -> Z.land op 32 = 0 -> Z.land op 64 <> 0 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
  LayoutA.amem_rng S 7176 -> LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PW -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) ->
  cell s6a_segs M (shadow_of (ZP + 48)) 1 0 -> cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 272) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw pcb_disp)
                      (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__9)) (zw (S + 8))
                                      (Z_to_le_bytes 4 BAD)) (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 22 = zw ZP /\ getr R' 12 = zw PW /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [10; 11; 12; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP PW op left H9 H10 H19 HFA HS HSa HZ HZa HPW Hl Hop H32 H64 DS DZS DZF AmS AmZ AmF C264 C296
    C400 C192 ShZ C200 C360 Sh8 C368 C272 WZ W8 W392 Rf Rs Rsh Rz Rzsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ.
  unfold SHB in R8, RZ.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
  pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as A8Z.
  pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZ.
  unfold ls_E, pcb_disp, BAD in *. symex_pc_lit.
  symexF_open s6a_segs llD_C 40%nat [false; false; true; false; true; true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0);
     RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 16209); RVal (ELit 0)]
    [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 256); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^60); (38%nat, 2^60);
     (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^60)]
    NoRegions [FA; op; left; ZP; PW; AddrA.f_ib_in; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); S + 8]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try bits_side.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LBD" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.
End FXG.
