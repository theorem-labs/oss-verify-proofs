(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool FMapPositive.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.LN.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv HarnessKit HarnessFacts HarnessSmallFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FMQ6M Require Import CallocLib6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require Import IS6 InflRod6 InflCtx6 InflArmLib6.
Local Ltac Zify.zify_post_hook ::= idtac.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* pc-inflate U5 (b), 2026-11-04: minigzip-ubsan has no inflateInit_ (gz_look calls inflateInit2_); its walk (pc6_ii,
   IIF, ii_run below) is commented out. The generic lemmas (zblock ..) stay: ITok6 reads zblock.
Definition pc6_ii : Z := (addr! (AddrU.f_inflateInit_ + 0x68)).      (* [comment removed for export] *)
*)

(* [comment removed for export] *)
Definition KI6 : Z := 7.
Definition is0c : inflate_state :=
  mkIS 16180 0 5 0 (-1) 32768 0 0 0 15 0 0 0 (arr_make 0 0) None 0 0 0 0 0 (CDyn 0) (CDyn 0) 0 0 0 0 0 0 0
       (arr_make 320 0) (arr_make 288 0) (arr_make 1444 0) 1 (-1) 0 7%N.
Lemma is0_eq : is0 KI6 = is0c.
Proof. reflexivity. Qed.
Lemma arr_get_make0 : forall n i, arr_get (arr_make n 0) i = 0.
Proof. intros n i. unfold arr_get, arr_make. cbn. rewrite FMapPositive.PositiveMap.gempty. destruct (_ && _)%bool; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma cell_av : forall m a a' (w : nat) v v',
  cell s6u_segs m a w v -> a = a' -> v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) -> cell s6u_segs m a' w v'.
Proof. intros m a a' w v v' H <- E. exact (cell_eqm s6u_segs m a w v v' H E). Qed.
Lemma cell_sd_lo : forall m a v, 0 <= a -> a + 8 <= 2 ^ 64 ->
  cell s6u_segs (wbytes m (zw a) (Z_to_le_bytes 8 v)) a 4 v.
Proof.
  intros m a v Ha Hb. rewrite wbytes_sd_split.
  apply cell_write_other; [apply cell_write_same; cbn; lia | lia | cbn; lia | lia | cbn; lia | cbn; lia].
Qed.
Lemma cell_sd_hi : forall m a v, 0 <= a -> a + 8 <= 2 ^ 64 ->
  cell s6u_segs (wbytes m (zw a) (Z_to_le_bytes 8 v)) (a + 4) 4 (Z.shiftr v 32).
Proof. intros m a v Ha Hb. rewrite wbytes_sd_split. apply cell_write_same; cbn; lia. Qed.
(* [comment removed for export] *)
Definition zblock (m : word -> option byte) (P N : Z) : Prop :=
  forall x : word, P <= bv_unsigned x < P + N -> m x = Some (Z_to_bv 8 0).
Lemma cell_zero_of_zblock : forall m P N a (w : nat),
  zblock m P N -> P <= a -> a + Z.of_nat w <= P + N -> 0 <= P -> P + N < 2 ^ 64 ->
  cell s6u_segs m a w 0.
Proof.
  intros m P N a w Hz H1 H2 H3 H4. unfold cell.
  apply rdn_pointwise; [apply length_Z_to_le_bytes | rewrite u_zw_small by lia; lia |].
  intros j Hj. rewrite u_zw_small by lia.
  rewrite (Hz (Z_to_bv 64 (a + Z.of_nat j))) by (change (Z_to_bv 64 (a + Z.of_nat j)) with (zw (a + Z.of_nat j)); rewrite u_zw_small by lia; lia).
  f_equal. clear. revert j. induction w as [|w IH]; intros [|j]; cbn; try reflexivity. apply IH.
Qed.
Lemma cells_zero_of_zblock : forall m P N Q st (w : nat) n f,
  zblock m P N -> (forall i, f i = 0) -> Z.of_nat w <= st ->
  P <= Q -> Q + st * n <= P + N -> 0 <= P -> P + N < 2 ^ 64 -> 0 <= n ->
  cells s6u_segs m Q st w n f.
Proof.
  intros m P N Q st w n f Hz Hf Hw H1 H2 H3 H4 Hn i Hi. rewrite Hf.
  apply (cell_zero_of_zblock m P N); [exact Hz | nia | nia | lia | lia].
Qed.

(* [comment removed for export] *)
End FXG.
Ltac pg := match goal with |- ?G => idtac "SIDE-FAIL" G; fail end.
Ltac lenlia := cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia.
Ltac hcell_other base_tac :=
  apply cell_write_other; [ | first [lia|pg] | first [lenlia|pg] | first [lia|pg] | first [lenlia|pg] | first [lenlia | pg] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac zcell ZP :=
  lazymatch type of ZP with zblock ?M ?P ?N =>
  lazymatch goal with |- cell _ _ ?a ?w ?v =>
    apply (cell_av M a a w 0 v); [apply (cell_zero_of_zblock M P N); [exact ZP | lia | lenlia | lia | lia] | reflexivity | cbn; reflexivity]
  end end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac split_addr A :=
  lazymatch A with
  | ?B + ?k => constr:((B, k))
  | _ => constr:((A, 0))
  end.
Ltac hcell base_tac :=
  rewrite ?word_le_Z;
  lazymatch goal with
  | |- cell _ (wbytes _ (zw ?A) (Z_to_le_bytes ?wn ?v)) ?A' ?w _ =>
      let Bk := split_addr A in let Bo := split_addr A' in
      lazymatch Bk with (?B, ?k) =>
      lazymatch Bo with (?B', ?o) =>
      tryif constr_eq B B' then
       (let same := eval cbv in (Z.eqb o k && Nat.eqb w wn) in
        lazymatch same with
        | true => eapply cell_av; [apply cell_write_same; cbn; lia | lia | first [f_equal; lia | cbn; reflexivity] ]
        | false =>
            let lo := eval cbv in (Z.eqb o k && Nat.eqb w 4 && Nat.eqb wn 8) in
            lazymatch lo with
            | true => eapply cell_av; [apply cell_sd_lo; cbn; lia | lia | first [f_equal; lia | cbn; reflexivity] ]
            | false =>
                let hi := eval cbv in (Z.eqb o (k + 4) && Nat.eqb w 4 && Nat.eqb wn 8) in
                lazymatch hi with
                | true => eapply cell_av; [apply cell_sd_hi; cbn; lia | lia | first [f_equal; lia | cbn; reflexivity] ]
                | false => hcell_other base_tac; hcell base_tac
                end
            end
        end)
      else (hcell_other base_tac; hcell base_tac)
      end end
  | |- cell _ (wbytes _ _ _) _ _ _ => hcell_other base_tac; hcell base_tac
  | |- _ => first [ base_tac | match goal with |- ?G => idtac "HCELL-BASE-FAIL" G; fail end ]
  end.
Ltac hcells base_tac :=
  rewrite ?word_le_Z;
  lazymatch goal with
  | |- cells _ (wbytes _ _ _) _ _ _ _ _ =>
      apply cells_write_other; [ | lenlia | lia | lenlia | lia | lenlia | lenlia]; hcells base_tac
  | |- _ => first [ base_tac | match goal with |- ?G => idtac "HCELLS-BASE-FAIL" G; fail end ]
  end.
Ltac hagree :=
  lazymatch goal with
  | |- agree_out _ _ (wbytes _ _ _) =>
      apply agree_out_wbytes; [hagree | lia | cbn; lia
        | cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ];
          repeat first [ apply sub_franges_here; lia | apply sub_franges_later ] ]
  | |- _ => apply agree_out_refl
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Lemma land7_zero : forall a, (8 | a) -> Z.land a 7 = 0.
Proof.
  intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8.
  apply Z.mod0_divide. exact H.
Qed.
Lemma div8_of_mod16 : forall a, a mod 16 = 0 -> (8 | a).
Proof.
  intros a H. apply (Z.divide_trans 8 16 a); [exists 2; reflexivity | apply Z.mod_divide; [lia | exact H]].
Qed.
Lemma div8_of_mod8 : forall a, a mod 8 = 0 -> (8 | a).
Proof. intros a H. apply Z.mod_divide; [lia | exact H]. Qed.
End FXG.
Ltac div8 :=
  first [ apply div8_of_mod16; assumption
        | apply div8_of_mod8; assumption
        | lazymatch goal with
          | |- (8 | ?a + ?b) => apply Z.divide_add_r; [div8 | div8]
          | |- (8 | ?a - ?b) => apply Z.divide_sub_r; [div8 | div8]
          | |- (8 | ?k) => let q := eval cbv in (k / 8) in exists q; reflexivity
          end ].
Ltac ub_align :=
  lazymatch goal with
  | |- Z.land ?a 7 = 0 => apply land7_zero; div8
  | |- Z.land ?a 7 mod ?m = 0 => rewrite (land7_zero a); [reflexivity | div8]
  | |- ?a mod 2 ^ 3 = 0 => change (a mod 8 = 0); apply Z.mod0_divide; div8
  | |- ?a mod 8 = 0 => apply Z.mod0_divide; div8
  | |- ~ (_ <> 0) => let H := fresh in intros H; apply H; ub_align
  | |- _ <> 0 -> False => let H := fresh in intros H; apply H; ub_align
  end.
(* pc-inflate U5 (b): inflateInit_'s walk, not in minigzip-ubsan:
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Definition IIF (t strm p : Z) : franges := [(t - 80, 80); (strm, 112); (p, 7160)].

(* [comment removed for export] *)
Lemma ii_run : forall (R : bvmap 5 word) (M : word -> option byte) (t p strm ra v16 v24 v32 : Z),
  getr R 2 = zw (t - 32) -> getr R 10 = zw p -> getr R 18 = zw strm ->
  strm mod 8 = 0 -> p mod 16 = 0 ->      (* [comment removed for export] *)
  cell s6u_segs M (strm + 64) 8 AddrU.f_zcalloc -> cell s6u_segs M (strm + 72) 8 AddrU.f_zcfree ->
  cell s6u_segs M (t + -8) 8 ra -> cell s6u_segs M (t + -16) 8 v16 -> cell s6u_segs M (t + -24) 8 v24 -> cell s6u_segs M (t + -32) 8 v32 ->
  zblock M p 7160 ->
  0 < p -> p + 7160 < 2 ^ 63 -> 80 <= t -> t < 2 ^ 63 -> 0 < strm -> strm + 112 < 2 ^ 63 ->
  0 <= ra < 2 ^ 64 -> ra mod 2 = 0 -> 0 <= v16 < 2 ^ 64 -> 0 <= v24 < 2 ^ 64 -> 0 <= v32 < 2 ^ 64 ->
  sep (t - 80) 80 p 7160 -> sep (t - 80) 80 strm 112 -> sep strm 112 p 7160 ->
  mapped M (t - 80) 80 -> mapped M p 7160 -> mapped M strm 112 ->
  exists R' M',
    msteps s6u_segs (mkst R (Z_to_bv 64 pc6_ii) M s6u_rom) (mkst R' (Z_to_bv 64 ra) M' s6u_rom)
    /\ getr R' 2 = zw t /\ getr R' 10 = zw 0 /\ getr R' 8 = zw v16 /\ getr R' 9 = zw v24 /\ getr R' 18 = zw v32
    /\ (forall rg, reg_in rg [1; 2; 8; 9; 10; 11; 12; 13; 14; 18]%bv = false -> getr R' rg = getr R rg)
    /\ is6_scalars M' p (ISP strm 0) is0c /\ is6_arrays M' p is0c
    /\ cell s6u_segs M' (strm + 16) 8 0 /\ cell s6u_segs M' (strm + 40) 8 0 /\ cell s6u_segs M' (strm + 48) 8 0
    /\ cell s6u_segs M' (strm + 56) 8 p /\ cell s6u_segs M' (strm + 64) 8 AddrU.f_zcalloc /\ cell s6u_segs M' (strm + 72) 8 AddrU.f_zcfree
    /\ cell s6u_segs M' (strm + 96) 8 1
    /\ (forall a (w : nat) v, In a [strm; strm + 8; strm + 24; strm + 32; strm + 80; strm + 88] -> cell s6u_segs M a w v -> (w <= 8)%nat -> cell s6u_segs M' a w v)
    /\ agree_out (IIF t strm p) M M' /\ mem_grows M M'.
Proof.
  intros R M t p strm ra v16 v24 v32 G2 G10 G18 Hs8 Hp16 C64 C72 Cm8 Cm16 Cm24 Cm32 ZP Hp0 Hp1 Ht0 Ht1 Hs0 Hs1 Hra RA2 Hv16 Hv24 Hv32 SEP1 SEP2 SEP3 MF MP MS.
  unfold mapped, sep in *.
  symex s6u_segs (CFG [] [] [EVar 35%nat] [] []) 160%nat
    [false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; true]
    [RVal (ELit AddrU.f_zcalloc); RVal (ELit AddrU.f_zcfree); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EAdd (EVar 32%nat) (ELit (-32))); (10, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64)]
    NoRegions [t; p; strm; ra; v16; v24; v32] NoVals F0 F0'
    (mkst R (Z_to_bv 64 pc6_ii) M s6u_rom) R' HR' Hfr Hms.
  all: try (lazymatch goal with |- exists _, _ => fail | |- _ => ub_align end).
  all: try (rewrite (land_m2_even ra) by exact RA2; reflexivity).   (* [comment removed for export] *)
  all: match goal with |- exists _, _ => idtac | |- ?G => idtac "II-LEFT" G end.
  clear Cm8 Cm16 Cm24 Cm32.
  match type of Hms with msteps _ _ (mkst _ _ ?Mx _) => exists R', Mx end.
  split; [by_run Hms|]. clear Hms.
  symex_reg HR' (2%bv : reg) as Q2. symex_reg HR' (10%bv : reg) as Q10. symex_reg HR' (8%bv : reg) as Q8.
  symex_reg HR' (9%bv : reg) as Q9. symex_reg HR' (18%bv : reg) as Q18.
  split; [first [exact Q2 | rewrite Q2; f_equal; lia]|]. split; [exact Q10|]. split; [exact Q8|]. split; [exact Q9|]. split; [exact Q18|].
  split; [intros rg Hrg; apply Hfr; exact Hrg|]. clear HR' Hfr Q2 Q10 Q8 Q9 Q18.
  clear - ZP Hp0 Hp1 Ht0 Ht1 Hs0 Hs1 SEP1 SEP2 SEP3 C64 C72.
  split.
  { unfold is6_scalars, is6_vals, isl_vals, is6_layout, isl_layout.
    cbn -[Z.add Z.mul Z.shiftr wbytes Z_to_le_bytes word_to_le_bytes zw s6u_segs getr].
    repeat match goal with |- _ /\ _ => split end; try exact I.
    all: hcell ltac:(idtac; zcell ZP). }
  split.
  { unfold is6_arrays, is6_lensA, is6_workA, is6_codesA.
    split; [| split]; hcells ltac:(idtac; apply (cells_zero_of_zblock M p 7160); [exact ZP | intros i; cbn [is_lens is_work is_codes is0c]; apply arr_get_make0 | lenlia | lia | lia | lia | lia | lia]). }
  split; [hcell ltac:(fail)|]. split; [hcell ltac:(fail)|]. split; [hcell ltac:(fail)|]. split; [hcell ltac:(fail)|].
  split; [hcell ltac:(idtac; exact C64)|]. split; [hcell ltac:(idtac; exact C72)|]. split; [hcell ltac:(fail)|].
  split.
  { intros a w v Ha Hc Hw. cbn in Ha.
    assert (Hw8 : Z.of_nat w <= 8) by (clear - Hw; lia).
    repeat (destruct Ha as [<- | Ha]); [ .. | destruct Ha];
      repeat (apply cell_write_other; [ | first [lia|pg] | first [lenlia|pg] | first [lia|pg] | first [lenlia|pg] | first [lenlia|pg] ]); exact Hc. }
  split; [unfold IIF; hagree|].
  intros x Hx; repeat apply wbytes_grows; exact Hx.
Time Qed.
End FXG.
*)
