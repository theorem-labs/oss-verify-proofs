(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan longest_match,          ): part C of the walk for LmatchApi6a.longest_match_run6aF:
   the compare loop over its rounds (+0x270 to +0x4f8), the length and the best test (+0x4f8 to +0x518 or +0x55c),
   the next chain entry (+0x55c to +0x1dc or, past the lookahead clamp, +0x61c) and the epilogue (+0x61c to ra).
   D6U/Lmatch6u_run's cmp_loop / x1_step / next_step / exit_step, on the ASan code (part B has the rest).
   r1 (unit-d, with part A's S17 fix): the Zify override Local, so it does not reach the files that require this one. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Lmatch6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Lmatch6aB.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

(** * The chain count's arithmetic and the walk's fuel: D6U/Lmatch6u_run's, restated outside any section (U's copies
    sit in its Walk section and take its section facts, which lia's terms capture) *)
Lemma lmA_mod64_32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof.
  intros a. rewrite (Z.mod_eq a (2 ^ 64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64)) with (a + (- (2 ^ 32 * (a / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma szw32_decA : forall c, szwrap 32 (szwrap 32 c mod 2 ^ 64 + -1) = szwrap 32 (wrap32 (c - 1)).
Proof.
  intros c.
  rewrite <- (szwrap_mod 32 (szwrap 32 c mod 2 ^ 64 + -1)) by lia.
  rewrite <- (szwrap_mod 32 (wrap32 (c - 1))) by lia. f_equal.
  rewrite wrap32_mod, Z.mod_mod by lia.
  rewrite Z.add_mod by lia. rewrite lmA_mod64_32, szwrap32_mod. rewrite <- Z.add_mod by lia.
  first [reflexivity | f_equal; lia].
Qed.

Lemma szw32_zeroA : forall d, 0 <= d < 2 ^ 32 ->
  (d = 0 -> szwrap 32 d mod 2 ^ 64 = 0 /\ szwrap 32 d = 0) /\
  (d <> 0 -> szwrap 32 d mod 2 ^ 64 <> 0 /\ szwrap 32 d <> 0).
Proof.
  intros d Hd. split; intros Hz.
  - subst d. split; reflexivity.
  - destruct (Z_lt_le_dec d (2 ^ 31)) as [Hl|Hl].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
    + assert (E : szwrap 32 d = d - 2 ^ 32).
      { rewrite <- (szwrap32_small (d - 2 ^ 32)) by lia.
        rewrite <- (szwrap_mod 32 d) by lia. rewrite <- (szwrap_mod 32 (d - 2 ^ 32)) by lia. f_equal.
        replace (d - 2 ^ 32) with (d + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. reflexivity. }
      assert (E2 : (d - 2 ^ 32) mod 2 ^ 64 = d - 2 ^ 32 + 2 ^ 64).
      { replace (d - 2 ^ 32) with ((d - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
      rewrite E, E2. lia.
Qed.

Lemma lm_fuel_geA : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat (lm_fuel c).
Proof.
  intros c Hc. unfold lm_fuel. destruct (Z.eqb_spec c 0) as [E|E]; cbv beta iota.
  - rewrite positive_nat_Z. lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lm_fuel_posA : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat 0 -> False.
Proof. intros c Hc. destruct (Z.eqb_spec c 0); intros Hf; cbv beta iota in Hf; lia. Qed.

Lemma lm_fuel_nextA : forall c c' n, 0 <= c < 2 ^ 32 -> 1 <= c' -> c' = wrap32 (c - 1) ->
  (if c =? 0 then 4294967296 else c) <= Z.of_nat (Datatypes.S n) ->
  (if c' =? 0 then 4294967296 else c') <= Z.of_nat n.
Proof.
  intros c c' n Hc H1 -> Hf. rewrite Nat2Z.inj_succ in Hf.
  assert (H : wrap32 (c - 1) <= Z.of_nat n).
  { rewrite wrap32_mod. revert Hf. destruct (Z.eqb_spec c 0) as [E|E]; intros Hf; cbv beta iota in Hf.
    - subst c. change ((0 - 1) mod 2 ^ 32) with 4294967295. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.eqb_spec (wrap32 (c - 1)) 0); [lia | exact H].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).
Local Abbreviation LINV := (LINVa mem S sp p ds).

Let Hwb := lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := lma_pb _ _ _ _ _ _ _ HA.
Let HS := lma_S _ _ _ _ _ _ _ HA.
Let HW := lma_W _ _ _ _ _ _ _ HA.
Let HPV := lma_PV _ _ _ _ _ _ _ HA.
Let Hstr := lma_str _ _ _ _ _ _ _ HA.
Let Hwm := lma_wm _ _ _ _ _ _ _ HA.
Let HRF := HRFb RNG mem S sp p ds ra HA.
Let HRS := HRSb RNG mem S sp p ds ra HA.
Let HRW := HRWb RNG mem S sp p ds ra HA.
Let HRP := HRPb RNG mem S sp p ds ra HA.
Let HRI := HRIb RNG mem S sp p ds ra HA.
Let HRSd := HRSdb RNG mem S sp p ds ra HA.
Let HRWd := HRWdb RNG mem S sp p ds ra HA.
Let HRPd := HRPdb RNG mem S sp p ds ra HA.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lma_div_lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev p] => acc_div HRPd
      | context [p_window p] => acc_div HRWd
      | _ => acc_div HRSd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | context [p_prev p] => acc_by HRP
      | context [p_window p] => acc_by HRW
      | context [S] => acc_by HRS
      | _ => acc_by HRI
      end
  end.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.
(* before the run tactics: an Ltac names a Let only if it is already bound (else it takes the global wb_get) *)
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

(*           (    ,       's WATCH       , proof only): the run wrappers try side_closer (and nrunA a lia) on every goal
   symexF leaves, the run goal `exists R : bvmap 5 word, mstepsF ..` too, where every branch fails at a cost (      a5p4:
   11 such calls, up to 2.5 s each in lma_div_lia alone); lmc_side_goal stops them at once on that goal *)
Local Ltac lmc_side_goal := lazymatch goal with |- @ex (bvmap _ _) _ => fail "run goal" | _ => idtac end.

Local Ltac side_closer :=
  first [ assumption
        | lmc_side_goal; first [ solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | solve [ sh_sep ]
        (* an address through sext32 (x2's scan_end1): the wrap and the mod first *)
        | solve [ lma_szw_small; rewrite ?Z.mod_small by lia;
                   first [ sh_rd | symexF_acc | sh_sep | lia | (unfold F1 in *; symex_read_auto) ] ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ] ] ].

Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** * The compare loop over its rounds: +0x270 to the length's computation (+0x4f8), ra = W + scan' *)
Lemma cmp_loopA : forall n regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 12 = zw (W + strstart) -> getr regs 26 = zw k -> getr regs 10 = zw (W + cur) ->
  getr regs 19 = zw (W + 5 + cur) -> getr regs 17 = zw 2147450880 -> getr regs 24 = zw 250 ->
  0 <= k <= 248 -> (256 - k) mod 8 = 0 -> 256 - k <= 8 * Z.of_nat n -> 0 <= cur < strstart ->
  let scan' := lm_cmp_loop n w (strstart + k + 2) (cur + k + 2) strend in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x270)) : word) m s6a_rom)
                    (mkst R ((waddr! (AddrA.f_longest_match + 0x4f8)) : word) m s6a_rom)
    /\ getr R 1 = zw (W + scan')
    /\ (forall r : reg, reg_in r [1; 9; 15; 16; 20; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m ms sv k cur HI H12 H26 H10 H19 H17 H24 Hk Hmod Hfuel Hcur; [lia|].
  destruct (cmp_roundA RNG mem S sp p ds ra HA regs m ms sv k cur HI H12 H26 H10 H19 H17 H24 Hk Hcur)
    as (R1 & sc' & mt' & ok & Hck & Hms1 & HC & HX & Hfr1).
  pose proof (lm_cmpk_bound _ _ _ _ _ _ _ Hck) as Hb. change (Z.of_nat 8) with 8 in Hb.
  cbn zeta. cbn [lm_cmp_loop]. rewrite Hck.
  destruct ok.
  - destruct (lm_cmpk_true _ _ _ _ _ _ Hck) as [-> ->]. change (Z.of_nat 8) with 8 in *.
    destruct (Z_lt_le_dec (strstart + k + 2 + 8) strend) as [L|L].
    + rewrite (proj2 (Z.ltb_lt _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      pose proof (HC eq_refl) as A26.
      assert (Hm8 : (256 - k - 8) mod 8 = 0) by (rewrite Zminus_mod, Hmod; reflexivity).
      pose proof (Lmatch6u_run.mod8_pos_ge (256 - k - 8) ltac:(lia) Hm8) as Hk8.
      destruct (IH R1 m ms sv (k + 8) cur HI ltac:(via1 Hfr1 H12) A26 ltac:(via1 Hfr1 H10)
                  ltac:(via1 Hfr1 H19) ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H24) ltac:(lia)
                  ltac:(replace (256 - (k + 8)) with (256 - k - 8) by lia; exact Hm8)
                  ltac:(lia) Hcur)
        as (R2 & Hms2 & B1 & Hfr2).
      replace (strstart + (k + 8) + 2) with (strstart + k + 2 + 8) in * by lia.
      replace (cur + (k + 8) + 2) with (cur + k + 2 + 8) in * by lia.
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact B1|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + rewrite (proj2 (Z.ltb_ge _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
  - cbn [andb] in Hms1, HX.
    exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
Qed.

(** * The length and the best test: +0x4f8 to +0x518 (a longer match: past match_start's shadow check) or to the
    next chain entry (+0x55c) *)
Local Ltac x1runA dirs best len :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmXa 20%nat dirs
    [RVal (EAdd (EAdd (EVar 36) (EVar 37)) (ELit 258)); RVal (ELit 0)]
    [(1, EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46)); (30, EVar 34); (13, EAdd (EVar 32) (ELit 176));
     (17, ELit 2147450880); (2, EAdd (EVar 45) (ELit (-144)))]
    [(32%nat, 2 ^ 63); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1); (46%nat, 259)]
    NoRegions
    [S; 0; best; 0; W; strstart; 0; 0; 0; 0; 0; 0; 0; sp; len] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x4f8)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        exists R'; split; [exact Hms'|];
        split; [ first [ intros; discriminate
                       | intros _; split;
                         let A := fresh "A" in
                         lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A; rewrite A end;
                         first [ lma_zw_solve | f_equal; lma_szw_small; lia ] ] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma x1_stepA : forall regs m ms sv best len,
  LINV m ms sv ->
  getr regs 1 = zw (W + strstart + len) -> getr regs 30 = zw best -> getr regs 13 = zw (S + 176) ->
  getr regs 17 = zw 2147450880 -> getr regs 2 = zw (sp - 144) ->
  0 <= best <= 258 -> 2 <= len <= 258 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x4f8)) : word) m s6a_rom)
          (mkst R (if best <? len then ((waddr! (AddrA.f_longest_match + 0x518)) : word)
                   else ((waddr! (AddrA.f_longest_match + 0x55c)) : word)) m s6a_rom)
    /\ (best <? len = true -> getr R 16 = zw len /\ getr R 10 = zw (len - 258))
    /\ (forall r : reg, reg_in r [10; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv best len HI H1 H30 H13 H17 H2 Hbest Hlen.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cse & _).
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. unfold amem_rng, SHB, HIGHMEM_LO in AS.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  unfold ds6a_SIZE in *.
  clear HI ZW ZP pb_get Hpb HPV Hwm.
  destruct (Z.ltb_spec best len) as [C|C].
  - x1runA [false; false] best len.
  - x1runA [true] best len.
Qed.

(** * The longer match: match_start := cur (+0x518), then the nice break (to the lookahead clamp and +0x61c) or the
    new scan_end1 / scan_end (to +0x55c). The scan_end1 address is a2 + sext32(len - 258 + 257) *)
Definition clampA (b : Z) : Z := if b <? ds_lookahead ds then b else ds_lookahead ds.

Definition lmX2a : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x55c)); (addr! (AddrA.f_longest_match + 0x61c))]
      [AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46)) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (ESx 32 (EAdd (EVar 46) (ELit (-1))))) 0 1 0
          (EAdd (EVar 37) (ESx 32 (EAdd (EVar 46) (ELit (-1)))))].

Local Ltac x2runA dirs cur len nice :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmX2a 30%nat dirs
    [RVal (EVar 43); RVal (ELit 0); RVal (ELit 0)]
    [(11, EVar 33); (13, EAdd (EVar 32) (ELit 176)); (16, EVar 46); (10, EAdd (EVar 46) (ELit (-258)));
     (12, EAdd (EVar 36) (EVar 37)); (17, ELit 2147450880); (6, EVar 44); (2, EAdd (EVar 45) (ELit (-144)))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31);
     (45%nat, 2 ^ 63 + 1); (46%nat, 259)]
    NoRegions
    [S; cur; 0; 0; W; strstart; 0; 0; 0; 0; 0; nice; ds_lookahead ds; sp; len] NoVals F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x518)) : word) m s6a_rom) R HR Hfr Hms;
  first
    [ side_closer
    | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
        let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
        exists R'; split; [exact Hms'|];
        symex_reg HR (30%bv : reg) as A; split; [rewrite A; unfold clampA; lma_zw_solve|];
        split; [ first [ intros; discriminate
                       | intros _; symex_reg HR (29%bv : reg) as B; symex_reg HR (8%bv : reg) as C;
                         unfold F1 in B, C; rewrite ?szwrap32_small in B by lia;
                         rewrite wb_get in B by lia; rewrite wb_get in C by lia;
                         split; [ rewrite B; first [ lma_zw_solve | do 2 f_equal; lia ]
                                | rewrite C; first [ lma_zw_solve | do 2 f_equal; lia ] ] ] |];
        lma_fr_weak Hfr
      end ]
  end.

Lemma x2_stepA : forall regs m ms sv cur len,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 13 = zw (S + 176) -> getr regs 16 = zw len -> getr regs 10 = zw (len - 258) ->
  getr regs 12 = zw (W + strstart) -> getr regs 17 = zw 2147450880 -> getr regs 6 = zw (ds_lookahead ds) ->
  getr regs 2 = zw (sp - 144) ->
  0 <= cur < 2 ^ 31 -> 2 <= len <= 258 ->
  let nice := nicev ds in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x518)) : word) m s6a_rom)
          (mkst R (if nice <=? len then ((waddr! (AddrA.f_longest_match + 0x61c)) : word)
                   else ((waddr! (AddrA.f_longest_match + 0x55c)) : word))
                  (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) s6a_rom)
    /\ getr R 30 = zw (if nice <=? len then clampA len else len)
    /\ (nice <=? len = false ->
        getr R 29 = zw (arr_get w (strstart + len - 1)) /\ getr R 8 = zw (arr_get w (strstart + len)))
    /\ (forall r : reg, reg_in r [8; 10; 15; 29; 30]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv cur len HI H11 H13 H16 H10 H12 H17 H6 H2 Hcur Hlen nice.
  pose proof (LINV_win RNG mem S sp p ds ra HA m ms sv HI) as Hcw.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  destruct HI as (Hag & Hms0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & _ & Hm1 & Hm2 & Hgr).
  pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW. unfold amem_rng, SHB, HIGHMEM_LO in AW.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  pose proof (lma_look _ _ _ _ _ _ _ HA) as Hlook. pose proof (lma_nice _ _ _ _ _ _ _ HA) as Hnice.
  pose proof (lma_dspS _ _ _ _ _ _ _ HA) as DspS. unfold LM_FRAME6a in DspS.
  pose proof (lma_dSW _ _ _ _ _ _ _ HA) as DSW.
  (* folded, for sh_sep: the shadow bytes the reload reads against the match_start store *)
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as ASf. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AWf.
  assert (Hnv : 0 <= nice <= 258)
    by (unfold nice, nicev; destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia).
  unfold mapped in Hm1, Hm2. unfold ds6a_SIZE in *.
  clear ZS ZP pb_get Hpb HPV Hwm.
  destruct (Z.leb_spec nice len) as [C1|C1].
  - destruct (Z_lt_le_dec len (ds_lookahead ds)) as [C2|C2].
    + x2runA [true; true] cur len nice.
    + x2runA [true; false] cur len nice.
  - x2runA [false; false; false] cur len nice.
Qed.

(** * The next chain entry: cur := prev[cur & wmask] behind its shadow byte, the limit test, the chain count (s2,
    32-bit), to the chain loop's head (+0x1dc) or, past the lookahead clamp (+0x614), the epilogue (+0x61c) *)
Local Ltac nrunA dirs cur chain limit best Hpv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmXa 30%nat dirs
      [RVal (ELit 0)]
      [(11, EVar 33); (28, EVar 41); (7, EVar 40); (17, ELit 2147450880); (31, EVar 42); (18, EVar 35);
       (30, EVar 34); (6, EVar 44)]
      [(33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 31); (44%nat, 2 ^ 31)] NoRegions
      [0; cur; best; szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; ds_w_mask ds; limit; 0; ds_lookahead ds] NoVals
      F1 F0' RNG
      (mkst regs ((waddr! (AddrA.f_longest_match + 0x55c)) : word) m s6a_rom) R HR Hfr Hms;
  first [ solve [ lmc_side_goal; unfold F1 in *; rewrite ?Hpv; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia ]
        | side_closer
        | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
            let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
            exists R'; split; [exact Hms'|];
            symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
            symex_reg HR (18%bv : reg) as B;
            symex_reg HR (30%bv : reg) as C;
            split; [exact A|]; split; [rewrite B; first [assumption | exact (zw_mod _)]|];
            split; [rewrite C; unfold clampA; lma_zw_solve|]; lma_fr_weak Hfr
          end ]
  end.

Lemma next_stepA : forall regs m ms sv cur chain limit best,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 28 = zw (ds_w_mask ds) -> getr regs 7 = zw PV ->
  getr regs 17 = zw 2147450880 -> getr regs 31 = zw limit -> getr regs 18 = zw (szwrap 32 chain) ->
  getr regs 30 = zw best -> getr regs 6 = zw (ds_lookahead ds) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 -> 0 <= best <= 258 ->
  let cur' := arr_get pv (Z.land cur (ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (wrap32 (chain - 1)) 0) in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x55c)) : word) m s6a_rom)
              (mkst R (if cont then ((waddr! (AddrA.f_longest_match + 0x1dc)) : word)
                       else ((waddr! (AddrA.f_longest_match + 0x61c)) : word)) m s6a_rom)
    /\ getr R 11 = zw cur'
    /\ getr R 18 = zw (szwrap 32 (if limit <? cur' then wrap32 (chain - 1) else chain))
    /\ getr R 30 = zw (if cont then best else clampA best)
    /\ (forall r : reg, reg_in r [10; 11; 18; 30]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m ms sv cur chain limit best HI H11 H28 H7 H17 H31 H18 H30 H6 Hcur Hch Hlim Hbest.
  pose proof (LINV_prev RNG mem S sp p ds ra HA m ms sv HI) as Hcp.
  destruct (LINV_shz RNG mem S sp p ds ra HA m ms sv HI) as (ZS & ZW & ZP).
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (lma_aP _ _ _ _ _ _ _ HA) as AP. unfold amem_rng, SHB, HIGHMEM_LO in AP.
  pose proof (lma_look _ _ _ _ _ _ _ HA) as Hlook.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H18m : getr regs 18 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H18).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zeroA (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_decA; reflexivity).
  assert (Hdec18 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_decA; reflexivity).
  clear HI ZS ZW wb_get Hwb HS HW Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb].
  - destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2]; cbn [negb].
    + destruct (Z_lt_le_dec best (ds_lookahead ds));
      [nrunA [false; false; false; true] cur chain limit best Hpv
      |nrunA [false; false; false; false] cur chain limit best Hpv].
    + nrunA [false; false; true] cur chain limit best Hpv.
  - destruct (Z_lt_le_dec best (ds_lookahead ds));
    [nrunA [false; true; true] cur chain limit best Hpv
    |nrunA [false; true; false] cur chain limit best Hpv].
Qed.

(** * The epilogue: +0x61c to ra, a0 := the result, ra and s0 - s11 back from the frame *)
Definition svA_ok (sv : svA) : Prop :=
  0 <= a1 sv < 2 ^ 64 /\ 0 <= a8 sv < 2 ^ 64 /\ 0 <= a9 sv < 2 ^ 64 /\ 0 <= a18 sv < 2 ^ 64
  /\ 0 <= a19 sv < 2 ^ 64 /\ 0 <= a20 sv < 2 ^ 64 /\ 0 <= a21 sv < 2 ^ 64 /\ 0 <= a22 sv < 2 ^ 64
  /\ 0 <= a23 sv < 2 ^ 64 /\ 0 <= a24 sv < 2 ^ 64 /\ 0 <= a25 sv < 2 ^ 64 /\ 0 <= a26 sv < 2 ^ 64
  /\ 0 <= a27 sv < 2 ^ 64.

Lemma svA_of_ok : forall regs, svA_ok (svA_of regs).
Proof.
  intros regs. unfold svA_ok, svA_of; cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27].
  repeat split; apply u64_range.
Qed.

Definition lmEa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 46%nat] [(addr! (AddrA.f_longest_match + 0x1dc))] [].

Local Ltac erunA resv sv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs lmEa 20%nat NoDirs
    [RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh]
    [(30, EVar 34); (2, EVar 45)]
    [(34%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; resv; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; sp - 144]
    [bv_unsigned ra; a8 sv; a9 sv; a18 sv; a19 sv; a20 sv; a21 sv; a22 sv; a23 sv; a24 sv; a25 sv; a26 sv; a27 sv]
    F1 F0' RNG
    (mkst regs ((waddr! (AddrA.f_longest_match + 0x61c)) : word) m s6a_rom) R HR Hfr Hms;
  first
  [ side_closer
  | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ _ _) |- _ =>
      let A := fresh "A" in
      exists R'; split; [exact Hms'|];
      repeat lazymatch goal with
        | |- getr R' ?r = _ /\ _ =>
            split; [ symex_reg HR r as A; rewrite A; first [ lma_zw_solve | rewrite zw_u; reflexivity ] |]
        end;
      lma_fr_weak Hfr
    end ]
  end.

Lemma exit_stepA : forall regs m ms sv resv,
  LINV m ms sv -> svA_ok sv -> a1 sv = bv_unsigned ra ->
  getr regs 30 = zw resv -> getr regs 2 = zw (sp - 144) -> 0 <= resv < 2 ^ 31 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_longest_match + 0x61c)) : word) m s6a_rom)
                    (mkst R ra m s6a_rom)
    /\ getr R 10 = zw resv /\ getr R 1 = zw (a1 sv)
    /\ getr R 8 = zw (a8 sv) /\ getr R 9 = zw (a9 sv) /\ getr R 18 = zw (a18 sv)
    /\ getr R 19 = zw (a19 sv) /\ getr R 20 = zw (a20 sv) /\ getr R 21 = zw (a21 sv)
    /\ getr R 22 = zw (a22 sv) /\ getr R 23 = zw (a23 sv) /\ getr R 24 = zw (a24 sv)
    /\ getr R 25 = zw (a25 sv) /\ getr R 26 = zw (a26 sv) /\ getr R 27 = zw (a27 sv)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
        getr R r = getr regs r).
Proof.
  intros regs m ms sv resv HI Hsv Hv1 H30 H2 Hresv.
  destruct HI as (Hag & Hms0 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27
                  & Cn & Cw5 & Cse & Hm1 & Hm2 & Hgr).
  destruct Hsv as (R1 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27).
  rewrite Hv1 in C1, R1. rewrite Hv1.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as Hhi. unfold LM_FRAME6a, HIGHMEM_LO in Hhi.
  (* the ret: ra is even *)
  assert (Hrz : zw (Z.land (bv_unsigned ra) (-2)) = zw (bv_unsigned ra)).
  { pose proof (lma_ret _ _ _ _ _ _ _ HA) as Hr. unfold ret_ok, v_jalr, jalr_tgtZ in Hr.
    rewrite Z.add_0_r in Hr. rewrite zw_u. exact Hr. }
  (* the frame cells in the form the restores read them: sp - 144 + offset *)
  replace (sp + -8) with (sp - 144 + 136) in C1 by lia. replace (sp + -16) with (sp - 144 + 128) in C8 by lia.
  replace (sp + -24) with (sp - 144 + 120) in C9 by lia. replace (sp + -32) with (sp - 144 + 112) in C18 by lia.
  replace (sp + -40) with (sp - 144 + 104) in C19 by lia. replace (sp + -48) with (sp - 144 + 96) in C20 by lia.
  replace (sp + -56) with (sp - 144 + 88) in C21 by lia. replace (sp + -64) with (sp - 144 + 80) in C22 by lia.
  replace (sp + -72) with (sp - 144 + 72) in C23 by lia. replace (sp + -80) with (sp - 144 + 64) in C24 by lia.
  replace (sp + -88) with (sp - 144 + 56) in C25 by lia. replace (sp + -96) with (sp - 144 + 48) in C26 by lia.
  replace (sp + -104) with (sp - 144 + 40) in C27 by lia.
  clear wb_get pb_get Hwb Hpb HS HW HPV Hwm Hstr.
  erunA resv sv.
Qed.

End Walk.
End FXG.
