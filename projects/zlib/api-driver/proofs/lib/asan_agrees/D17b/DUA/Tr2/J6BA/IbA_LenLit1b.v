(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): a literal on the dsl ASan image (the ASan twin of                  's
   ll_lit, cut at the store so the window's flush can share it), in the footprint form:
   - ll_room: from the op dispatch ls_E (+0x1974) with op = 0 and left != 0: s9 = in_desc (frame 392), a3 = put
     (frame 288), to the store ll_S (+0x1aa8);
   - ll_store: from ll_S (a3 = put, s6 = left): length's shadow checked through frame 344 (IbA_LenSym2a's tail),
     put's byte shadow-checked (0, or a partial granule the byte lies in), *put = length (= here.val), mode's shadow
     checked, put + 1 to frame 288, left - 1, then +0x424: mode := LEN (frame 256's BAD - 9), to the dispatch.
   zlib 1.4 (unit-d           , paths by                       ls_E TT; ll_S FFFT / FTTFT):
   - ll_room: from ls_E (+ 0x1928) with op = 0: s6 (frame 264 = ZP), a3 (frame 296 = W + put), s10 (frame 400 =
     in()); left = s3 != 0: to ll_S = + 0x1a78;
   - ll_store: from ll_S (a3 = put, s3 = left, s4 = &length's shadow byte): length's shadow checked through s4, put's
     byte shadow-checked, *put = length, mode's shadow checked, a2 = put + 1 (no spill: the head keeps put in a2),
     s3 = left - 1, mode := LEN (frame 272's BAD - 9) at + 0x404, `j + 0x364`: the head's shadow check of mode,
     `sd s3,392(s1)` at + 0x374, the dispatch + 0x378. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenLit1a.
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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_32_small, ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.

Definition ll_S : Z := (addr! (AddrA.f_inflateBack + 0x1a78)).   (* the literal's store; 1.3.1: + 0x1aa8 *)
Definition llS_C : cfg := CFG [] [] [] [ll_S] [].

(** op = 0, left != 0: strm, put and in() reloaded, to the store (zlib 1.4) *)
Lemma ll_room : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP PUT left : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> getr R 19 = zw left -> 0 < FA < 2 ^ 59 -> 0 < ZP < 2 ^ 47 ->
  0 <= PUT < 2 ^ 63 -> 0 < left < 2 ^ 31 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PUT -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom) (mkst R' (zw ll_S) M s6a_rom)
    /\ getr R' 22 = zw ZP /\ getr R' 13 = zw PUT /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [13; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP PUT left H9 H10 H19 HFA HZ HP Hl C264 C296 C400 Rf. unfold ls_E, ll_S. symex_pc_lit.
  symexF_open s6a_segs llS_C 10%nat [true; true] [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
    [(9, EVar 32%nat); (10, ELit 0); (19, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^60); (35%nat, 2^63); (36%nat, 2^60)]
    NoRegions [FA; left; ZP; PUT; AddrA.f_ib_in] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LRM" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (22%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
Qed.

Section Store.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S W WN PUT left val : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H13 : getr R 13 = zw PUT.
  Hypothesis H19 : getr R 19 = zw left.
  Hypothesis H20 : getr R 20 = zw ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HW : 0 <= W.
  Hypothesis HWN : 0 < WN.
  Hypothesis HWT : W + WN <= 2 ^ 47.
  Hypothesis HPUT : W <= PUT < W + WN.
  Hypothesis Hl : 0 < left < 2 ^ 31.
  Hypothesis Hv : 0 <= val < 256.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DWF : W + WN <= FA \/ FA + 472 <= W.
  Hypothesis DSW : S + 7176 <= W \/ W + WN <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmW : LayoutA.amem_rng W WN.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZW : shz s6a_segs M W WN.
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 (S + 108).
  Hypothesis C92 : cell s6a_segs M (S + 108) 4 val.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)).
  Hypothesis C256 : cell s6a_segs M (FA + 272) 8 BAD.
  Hypothesis C376 : cell s6a_segs M (FA + 368) 8 (S + 8).
  Hypothesis WP : forall x : word, PUT <= bv_unsigned x < PUT + 1 -> M x <> None.
  Hypothesis W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RW : rng RNG W WN.
  Hypothesis RWsh : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WN - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).

  (* zlib 1.4: *put = val, mode := LEN, the head's spill of left - 1 (1.3.1 stored put + 1 to frame 288 instead) *)
  Definition ll_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw PUT) (Z_to_le_bytes 1 val)) (zw (S + 8)) (Z_to_le_bytes 4 LEN)) (zw (FA + 392))
           (Z_to_le_bytes 8 (left - 1)).

  Lemma ll_store :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ll_S) M s6a_rom) (mkst R' (zw pcb_disp) ll_mem s6a_rom)
      /\ getr R' 12 = zw (PUT + 1) /\ getr R' 19 = zw (left - 1)
      /\ (forall q, reg_in q [10; 11; 12; 19]%bv = false -> getr R' q = getr R q).
  Proof using H9 H13 H19 H20 H25 HFA HS HSa HW HWN HWT HPUT Hl Hv DSF DWF DSW AmF AmS AmW ZS ZW C416 C92 C368 C256
              C376 WP W392 W8 Rf Rs Rsh RW RWsh.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range PUT ltac:(lia)) as RP.
    rewrite shadow_of_div in RP. unfold SHB in R8, RP, H25.
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as A8.
    pose proof (LayoutA.shadow_apart_or S 7176 W WN (S + 8) AmS AmW ltac:(lia)) as A8W.
    pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 8) AmS AmF ltac:(lia)) as A8F.
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF; hide DWF; hide DSW; hide A8W; hide A8F.
    unfold ll_S, pcb_disp, ll_mem, LEN, BAD in *. symex_pc_lit.
    destruct (sh_byte s6a_segs M W WN PUT ZW HW HWN ltac:(lia) HPUT) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs llD_C 40%nat [false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat);
         RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 40%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (13, EVar 33%nat); (19, EVar 34%nat); (20, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 2^31); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 256);
         (39%nat, 2^60); (40%nat, 2^60)]
        NoRegions [FA; PUT; left; 0; (S + 108) / 2 ^ 3 + 2147450880; S + 108; val; shadow_of (S + 8); S + 8]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a78))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LS0" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap64_small by lia; lia]|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap64_32_small, ?szwrap32_small by lia; lia
             | fr_done Hfr].
    - pose proof (addr_slow1 PUT k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs llD_C 40%nat [false; true; true; false; true]
        [RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
         RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 16209); RVal (EVar 40%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (13, EVar 33%nat); (19, EVar 34%nat); (20, EVar 36%nat); (25, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^47); (34%nat, 2^31); (35%nat, 8); (36%nat, 2^60); (37%nat, 2^60);
         (38%nat, 256); (39%nat, 2^60); (40%nat, 2^60)]
        NoRegions [FA; PUT; left; k; (S + 108) / 2 ^ 3 + 2147450880; S + 108; val; shadow_of (S + 8); S + 8]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a78))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LS1" G end.
      exists R'. split; [hms Hms|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap64_small by lia; lia]|].
      split; [symex_reg HR (19%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap64_32_small, ?szwrap32_small by lia; lia
             | fr_done Hfr].
  Qed.
End Store.
End FXG.
