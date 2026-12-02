(* ZIB_A, arm group LEN (g-residue,           ): a literal when the window is full, on the dsl ASan image (the ASan twins
   of J6BP/IbA_LenLit1p's ll_flush / ll_or_stop / ll_or_go), in the footprint form:
   - ll_flush: from the op dispatch ls_E (+0x1974) with op = 0 and left = 0: s9 = in_desc, ROOM's flush behind the
     shadow checks of &window / &wsize / &whave (frames 264 / 320 / 304): s6 = wsize, whave := wsize, out(out_desc
     (frame 160), window, wsize) through frame 296, s3 = window, ra = ll_OR (+0x1aa0);
   - ll_or_stop: out() refused: left (s6) back to frame 400, ret = Z_BUF_ERROR in s6 / s3, to inf_leave;
   - ll_or_go: out() took the window: a3 = s3 (put = window), to the store IbA_LenLit1b.ll_S.
   zlib 1.4 (unit-d           , paths by                       ls_E TFTFF to the call at + 0x1a64):
   - ll_flush: from ls_E (+ 0x1928) with op = 0 and left = s3 = 0: s6 / a3 / s10 reloaded (frames 264 / 296 / 400),
     the shadow checks of &window / &wsize / &whave (frames 304 / 320 / 280), a2 = window (frame 312), s10 = strm
     (`mv s10,s6`), s3 = wsize (frame 328), whave := wsize (frame 288), out(out_desc (frame 176), window, wsize) with
     s6 = window, ra = ll_OR = + 0x1a68;
   - ll_or_stop: out() refused (+ 0x28bc): `sd s3,392(s1)` (left = wsize), then + 0x273c: s8 = s3 = Z_BUF_ERROR,
     s6 = strm (`mv s6,s10`), to inf_leave;
   - ll_or_go: out() took the window: a3 = s6 (put = window), s6 = strm (`mv s6,s10`), s10 = in() (frame 400), to
     the store ll_S (s3 = left = wsize). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_DistPre IbA_LenSym2a IbA_LenLit1b.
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
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.

Definition ll_OR : Z := (addr! (AddrA.f_inflateBack + 0x1a68)).   (* out()'s return in LEN; 1.3.1: + 0x1aa0 *)
Definition llU_C : cfg := CFG [] [] [] [AddrA.f_ib_out] [].
Definition llL_C : cfg := CFG [] [] [] [pcb_leave] [].

Lemma ll_OR_ret : ret_ok (zw ll_OR).
Proof. unfold ll_OR, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

(** op = 0, left = 0: the window to out() *)
Lemma ll_flush : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP PUT W ws OD : Z),
  getr R 9 = zw FA -> getr R 10 = zw 0 -> getr R 19 = zw 0 ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 47 -> 0 <= PUT < 2 ^ 63 -> 0 <= W < 2 ^ 63 ->
  0 < ws < 2 ^ 31 -> 0 <= OD < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 264) 8 ZP -> cell s6a_segs M (FA + 296) 8 PUT -> cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  cell s6a_segs M (FA + 304) 8 (shadow_of (S + 88)) -> cell s6a_segs M (FA + 320) 8 (shadow_of (S + 72)) ->
  cell s6a_segs M (FA + 280) 8 (shadow_of (S + 76)) -> cell s6a_segs M (FA + 312) 8 (S + 88) ->
  cell s6a_segs M (FA + 328) 8 (S + 72) -> cell s6a_segs M (FA + 288) 8 (S + 76) ->
  cell s6a_segs M (FA + 176) 8 OD -> cell s6a_segs M (FA + 184) 8 AddrA.f_ib_out ->
  cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ls_E) M s6a_rom)
                (mkst R' (zw AddrA.f_ib_out) (wbytes M (zw (S + 76)) (Z_to_le_bytes 4 ws)) s6a_rom)
    /\ getr R' 10 = zw OD /\ getr R' 11 = zw W /\ getr R' 12 = zw ws /\ getr R' 1 = zw ll_OR
    /\ getr R' 19 = zw ws /\ getr R' 22 = zw W /\ getr R' 26 = zw ZP
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP PUT W ws OD H9 H10 H19 HFA HS HSa HZ HP HW Hws HOD DS AmS AmF ZS C264 C296 C400 C304 C320
    C280 C312 C328 C288 C176 C184 CW Cws W76 Rf Rs Rsh.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 88) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh72.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 76) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh64.
  pose proof (shadow_of_range (S + 88) ltac:(lia)) as R72. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
  pose proof (shadow_of_range (S + 76) ltac:(lia)) as R64. unfold SHB in R72, R60, R64.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 88) AmS AmS ltac:(lia)) as A72.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 72) AmS AmS ltac:(lia)) as A60.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 76) AmS AmS ltac:(lia)) as A64.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 76) AmS AmF ltac:(lia)) as F64.
  unfold ls_E, ll_OR. symex_pc_lit.
  symexF_open s6a_segs llU_C 40%nat [true; false; true; false; false]
    [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 44%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat);
     RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat);
     RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (ELit AddrA.f_ib_out)]
    [(9, EVar 32%nat); (10, ELit 0); (19, ELit 0)]
    [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^63); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60);
     (38%nat, 2^63); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^31); (42%nat, 2^60); (43%nat, 2^63); (44%nat, 2^60)]
    NoRegions [FA; ZP; PUT; shadow_of (S + 88); shadow_of (S + 72); S + 88; W; shadow_of (S + 76); S + 72; ws; S + 76;
               OD; AddrA.f_ib_in]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1928))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFL" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

(** out() refused: left (s3) to frame 392, ret = Z_BUF_ERROR in s8 / s3, s6 = strm, to inf_leave (zlib 1.4) *)
Lemma ll_or_stop : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP left rc : Z),
  getr R 10 = zw rc -> rc <> 0 -> 0 <= rc < 2 ^ 64 -> getr R 9 = zw FA -> getr R 19 = zw left ->
  getr R 26 = zw ZP -> 0 < FA < 2 ^ 59 -> 0 <= left < 2 ^ 63 -> 0 < ZP < 2 ^ 47 ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ll_OR) M s6a_rom)
                (mkst R' (zw pcb_leave) (wbytes M (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 19 = zw (-5) /\ getr R' 24 = zw (-5) /\ getr R' 22 = zw ZP
    /\ (forall q, reg_in q [19; 22; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP left rc H10 Hrc Hr H9 H19 H26 HFA Hl HZ WF Rf. unfold ll_OR, pcb_leave. symex_pc_lit.
  symexF_open s6a_segs llL_C 10%nat [true] (@nil (option expr))
    [(10, EVar 34%nat); (9, EVar 32%nat); (19, EVar 33%nat); (26, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 2^48)] NoRegions [FA; left; rc; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a68))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LOS" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

(** out() took the window: put = window (s6), s6 = strm, s10 = in(), to the store (zlib 1.4) *)
Lemma ll_or_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP W : Z),
  getr R 10 = zw 0 -> getr R 22 = zw W -> getr R 26 = zw ZP -> getr R 9 = zw FA ->
  0 <= W < 2 ^ 63 -> 0 < ZP < 2 ^ 47 -> 0 < FA < 2 ^ 59 ->
  cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ll_OR) M s6a_rom) (mkst R' (zw ll_S) M s6a_rom)
    /\ getr R' 13 = zw W /\ getr R' 22 = zw ZP /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [13; 22; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA ZP W H10 H22 H26 H9 HW HZ HFA C400 Rf. unfold ll_OR, ll_S. symex_pc_lit.
  symexF_open s6a_segs llS_C 10%nat [false] [RVal (EVar 35%nat)]
    [(10, ELit 0); (22, EVar 32%nat); (26, EVar 33%nat); (9, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^48); (34%nat, 2^59); (35%nat, 2^60)] NoRegions [W; ZP; FA; AddrA.f_ib_in]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1a68))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LOG" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.
End FXG.
