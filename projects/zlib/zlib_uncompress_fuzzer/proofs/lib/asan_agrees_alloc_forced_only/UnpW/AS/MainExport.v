(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec AxSymExec3 AxSymExec3Sound AsanAcct. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MainExport () := KReplay.lz_vm "##OhI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes3nat!sE>4lis!sF@prod00I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport4zexp!tY45Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloK!v@?2!sD=8positive!sKI3!t6@1!u6,5Lists7ListDef6Forall!u=>2leC!w-~!w-'2zvC!yD<sndC!u7::!u7%_ind!wj83and00!t%=fstC4!uq&!t$%4List8flat_mapK!zbA2K!zbA1!vZ~!vZ+8pagedown!t;~!t;+6pageup!yF<3add!sC=div!vpB1K!ziB!sGD2!tM=mul!|[G1!y%+9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!tr;7div_modC!{48not!s`<=mod_pos_boun!wJ=2l!siBneg!si25!uG$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!uE74True01C9!zur3Lib9LiaTuning9zify_done!tS82eq!#5v-!zS2:comparison!#5{=7!sL%eI!xu5:ZM!s1';!s\%!uX$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Po!|t0!#9F5!t_L!#5v<3nat!sEC1!vBN2!sRN1!u5K5!sOK7!sO66VarMap1t!vM8!sD,2!sD@1I!sD?!y\75Tauto8GFormula08I!u;C7!sQ'0C!su;5eK!#<Q4!#7b,uni!t\?4kind!w>8!t|35!sJF4K!uHL1!{O>5PExpr!x|F3Op2!x38!sp2!#>L=!v>$!t8J5!sm<6option!yI8!vC37!t;I!v?F5!sIE3!t_F3!ys<8B!sJ&!sH6!}z-CZ!sT$Checker_sou!zP?bool00K!sFA1!t@A=!t@0!sR6!}@&4f!#EV:5False00!#By~!#By'ivz_wf!#EI~!#EI'allow_of".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Inductive zexp : Type :=
| ZLit (z : Z)
| ZV (n : nat)                 (* [comment removed for export] *)
| ZAdd (a b : zexp)
| ZMul (a b : zexp)
| ZAnd (a b : zexp)            (* [comment removed for export] *)
| ZLtu (a b : zexp).           (* [comment removed for export] *)

Definition two64 : Z := 2 ^ 64.

Fixpoint zv (V : nat -> Z) (e : zexp) : Z :=
  match e with
  | ZLit z => z
  | ZV n => V n
  | ZAdd a b => zv V a + zv V b
  | ZMul a b => zv V a * zv V b
  | ZAnd a b => Z.land (zv V a) (zv V b)
  | ZLtu a b => Z.b2z (zv V a mod two64 <? zv V b mod two64)
  end.

Fixpoint zexp_eqb (x y : zexp) : bool :=
  match x, y with
  | ZLit a, ZLit b => Z.eqb a b
  | ZV a, ZV b => Nat.eqb a b
  | ZAdd a b, ZAdd a' b' | ZMul a b, ZMul a' b' | ZAnd a b, ZAnd a' b' | ZLtu a b, ZLtu a' b' =>
      zexp_eqb a a' && zexp_eqb b b'
  | _, _ => false
  end.

Lemma zexp_eqb_eq : forall x y, zexp_eqb x y = true -> x = y.
Proof.
  induction x; destruct y; cbn; intros H; try discriminate;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_prop in H as [? ?] end;
    f_equal; auto; first [apply Z.eqb_eq; assumption | apply Nat.eqb_eq; assumption].
Qed.

(* [comment removed for export] *)
Fixpoint zexp_of (e : expr) : option zexp :=
  match e with
  | ELit z => Some (ZLit z)
  | EVar n => Some (ZV n)
  | EAlu ALU_ADD a b => match zexp_of a, zexp_of b with Some x, Some y => Some (ZAdd x y) | _, _ => None end
  | EAlu ALU_AND a b => match zexp_of a, zexp_of b with Some x, Some y => Some (ZAnd x y) | _, _ => None end
  | EAlu ALU_SLTU a b => match zexp_of a, zexp_of b with Some x, Some y => Some (ZLtu x y) | _, _ => None end
  | EMd M_MUL a b => match zexp_of a, zexp_of b with Some x, Some y => Some (ZMul x y) | _, _ => None end
  | _ => None
  end.

(* [comment removed for export] *)
Definition mkaddr (b : zexp) (k : Z) : zexp :=
  match b with
  | ZLit z => ZLit (z + k)
  | _ => if Z.eqb k 0 then b else ZAdd b (ZLit k)
  end.

Lemma zv_mkaddr : forall V b k, zv V (mkaddr b k) = zv V b + k.
Proof. intros V b k. unfold mkaddr. destruct b; cbn; try lia; destruct (Z.eqb_spec k 0); cbn; lia. Qed.

(* [comment removed for export] *)
Definition uev (E : env) (n : nat) : Z := bv_unsigned (ev E n).

Lemma uev_range : forall E n, 0 <= uev E n < two64.
Proof. intros E n. unfold uev, two64. pose proof (bv_unsigned_in_range 64 (ev E n)) as H. unfold bv_modulus in H. exact H. Qed.

Lemma Z_to_bv64_mod : forall z, Z_to_bv 64 (z mod two64) = Z_to_bv 64 z.
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, two64. apply Z.mod_mod. lia. Qed.

Lemma land_wrap : forall a b, bv_wrap 64 (Z.land a b) = Z.land (bv_wrap 64 a) (bv_wrap 64 b).
Proof.
  intros a b. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !bv_wrap_spec, Z.land_spec by lia.
  destruct (bool_decide _); cbn; [reflexivity|]. reflexivity.
Qed.

Lemma zexp_of_sound : forall E e ze, zexp_of e = Some ze -> Z_to_bv 64 (zv (uev E) ze) = edenot E e.
Proof.
  intros E e. induction e; intros ze Hz; cbn in Hz; try discriminate.
  - injection Hz as <-. reflexivity.
  - injection Hz as <-. cbn. apply Z_to_bv_bv_unsigned.
  - destruct op; try discriminate;
      destruct (zexp_of e1) as [x|] eqn:E1; try discriminate; destruct (zexp_of e2) as [y|] eqn:E2; try discriminate;
      injection Hz as <-; cbn [zv edenot]; rewrite <- (IHe1 x eq_refl), <- (IHe2 y eq_refl); unfold alu64, alu.
    + apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. symmetry. apply bv_wrap_add_idemp.
    + unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, two64. cbn [Z.of_N].
      destruct (_ <? _); reflexivity.
    + apply bv_eq. rewrite bv_and_unsigned, !Z_to_bv_unsigned. apply land_wrap.
  - destruct op; try discriminate.
    destruct (zexp_of e1) as [x|] eqn:E1; try discriminate; destruct (zexp_of e2) as [y|] eqn:E2; try discriminate.
    injection Hz as <-. cbn [zv edenot]. rewrite <- (IHe1 x eq_refl), <- (IHe2 y eq_refl). unfold mul_div.
    apply bv_eq. rewrite bv_mul_unsigned, !Z_to_bv_unsigned. symmetry. apply bv_wrap_mul_idemp.
Qed.

Corollary zexp_of_unsigned : forall E e z, zexp_of e = Some z -> bv_unsigned (edenot E e) = zv (uev E) z mod two64.
Proof. intros E e z Hz. rewrite <- (zexp_of_sound E e z Hz), Z_to_bv_unsigned. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition vranges := list (nat * Z * Z).

Fixpoint vr_lookup (VR : vranges) (n : nat) : Z * Z :=
  match VR with
  | [] => (0, two64 - 1)
  | (k, lo, hi) :: r => if Nat.eqb k n then (Z.max lo 0, Z.min hi (two64 - 1)) else vr_lookup r n
  end.

Definition vr_sound (V : nat -> Z) (VR : vranges) : Prop :=
  (forall n, 0 <= V n < two64) /\ Forall (fun t => match t with (n, lo, hi) => lo <= V n <= hi end) VR.

Lemma vr_lookup_sound : forall V VR n, vr_sound V VR -> fst (vr_lookup VR n) <= V n <= snd (vr_lookup VR n).
Proof.
  intros V VR n [HV HF]. induction HF as [|[[k lo] hi] r Hk HF IH]; cbn.
  - specialize (HV n). lia.
  - destruct (Nat.eqb_spec k n); [subst; cbn; specialize (HV n); lia | exact IH].
Qed.

(* [comment removed for export] *)
Definition itv_scale (c : Z) (lo hi : Z) : Z * Z := (Z.min (c * lo) (c * hi), Z.max (c * lo) (c * hi)).

Lemma itv_scale_sound : forall c lo hi y, lo <= y <= hi -> fst (itv_scale c lo hi) <= c * y <= snd (itv_scale c lo hi).
Proof. intros c lo hi y Hy. unfold itv_scale; cbn. destruct (Z.le_gt_cases 0 c); nia. Qed.

Fixpoint zbnd (VR : vranges) (e : zexp) : option (Z * Z) :=
  match e with
  | ZLit z => Some (z, z)
  | ZV n => Some (vr_lookup VR n)
  | ZAdd a b => match zbnd VR a, zbnd VR b with Some (la, ha), Some (lb, hb) => Some (la + lb, ha + hb) | _, _ => None end
  | ZMul a b =>
      match zbnd VR a, zbnd VR b with
      | Some (la, ha), Some (lb, hb) =>
          if Z.eqb la ha then Some (itv_scale la lb hb)
          else if Z.eqb lb hb then Some (itv_scale lb la ha) else None
      | _, _ => None
      end
  | ZLtu _ _ => Some (0, 1)
  | ZAnd _ _ => None
  end.

Lemma zbnd_sound : forall V VR e lo hi, vr_sound V VR -> zbnd VR e = Some (lo, hi) -> lo <= zv V e <= hi.
Proof.
  intros V VR e. induction e; intros lo hi HV Hb; cbn in Hb |- *.
  - injection Hb as <- <-. lia.
  - injection Hb as E1. pose proof (vr_lookup_sound V VR n HV) as H. rewrite E1 in H. exact H.
  - destruct (zbnd VR e1) as [[la ha]|] eqn:Ea; [|discriminate]. destruct (zbnd VR e2) as [[lb hb]|] eqn:Eb; [|discriminate].
    injection Hb as <- <-. specialize (IHe1 la ha HV eq_refl). specialize (IHe2 lb hb HV eq_refl). lia.
  - destruct (zbnd VR e1) as [[la ha]|] eqn:Ea; [|discriminate]. destruct (zbnd VR e2) as [[lb hb]|] eqn:Eb; [|discriminate].
    specialize (IHe1 la ha HV eq_refl). specialize (IHe2 lb hb HV eq_refl).
    destruct (Z.eqb_spec la ha).
    + pose proof (itv_scale_sound la lb hb (zv V e2) IHe2) as X.
      destruct (itv_scale la lb hb) as [l' h']; cbn in X. injection Hb as <- <-.
      replace (zv V e1) with la by lia. exact X.
    + destruct (Z.eqb_spec lb hb); [|discriminate].
      pose proof (itv_scale_sound lb la ha (zv V e1) IHe1) as X.
      destruct (itv_scale lb la ha) as [l' h']; cbn in X. injection Hb as <- <-.
      replace (zv V e2) with lb by lia. rewrite Z.mul_comm. exact X.
  - discriminate.
  - injection Hb as <- <-. destruct (_ <? _); cbn; lia.
Qed.

(* [comment removed for export] *)
Definition exact_ok (VR : vranges) (b : zexp) : bool :=
  match zbnd VR b with Some (lo, hi) => (0 <=? lo) && (hi <? two64) | None => false end.

Lemma exact_ok_sound : forall V VR b, vr_sound V VR -> exact_ok VR b = true -> 0 <= zv V b < two64.
Proof.
  intros V VR b HV H. unfold exact_ok in H. destruct (zbnd VR b) as [[lo hi]|] eqn:Eb; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  pose proof (zbnd_sound V VR b lo hi HV Eb). lia.
Qed.

(* [comment removed for export] *)
Fixpoint var_ranges (kn : list kentry) : vranges :=
  match kn with
  | [] => []
  | KRange (EVar n) lo hi :: r => (n, lo, hi) :: var_ranges r
  | _ :: r => var_ranges r
  end.

Lemma var_ranges_sound : forall segs E M kn, know_ok segs E M kn -> vr_sound (uev E) (var_ranges kn).
Proof.
  intros segs E M kn HK. split; [apply uev_range|].
  induction kn as [|K r IH]; cbn; [constructor|].
  inversion HK as [|K' r' HK1 HKr]; subst.
  destruct K; try (apply IH; exact HKr). destruct e; try (apply IH; exact HKr).
  constructor; [|apply IH; exact HKr]. cbn in HK1. unfold uev. exact HK1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Inductive mfact : Type :=
| MCell  (a : zexp) (w : nat) (v : zexp)   (* [comment removed for export] *)
| MZeroC (a : zexp) (n : Z)                (* [comment removed for export] *)
| MRo    (a : zexp) (w : nat) (v : zexp)   (* [comment removed for export] *)
| MZero  (a : zexp) (n : Z)                (* [comment removed for export] *)
| MFill  (a : zexp) (n : Z) (c : Z)        (* [comment removed for export] *)
| MImg   (lo hi : Z)                       (* [comment removed for export] *)
| MWr    (a : zexp) (n : Z)                (* [comment removed for export] *)
(* [comment removed for export] *)
| MZeroS (a : zexp) (n : zexp)             (* [comment removed for export] *)
| MWrS   (a : zexp) (n : zexp).            (* [comment removed for export] *)

Inductive pfact : Type :=
| PVar   (n : nat) (lo hi : Z)             (* [comment removed for export] *)
| PRange (e : zexp) (lo hi : Z)            (* [comment removed for export] *)
| PDisj  (a1 : zexp) (n1 : Z) (a2 : zexp) (n2 : Z)    (* [comment removed for export] *)
| PDisjS (a1 n1 a2 n2 : zexp).             (* [comment removed for export] *)

Definition cellw (w : nat) (z : Z) : cell :=
  match w with
  | 8%nat => C8 (Z_to_bv 64 z)
  | 4%nat => C4 (Z_to_bv 64 z)
  | 2%nat => C2 (Z_to_bv 64 z)
  | _ => C1 (Z_to_bv 8 z)
  end.
Definition is_cellw (w : nat) : bool :=
  match w with 8%nat | 4%nat | 2%nat | 1%nat => true | _ => false end.

Definition zeros (n : Z) : list byte := repeat (Z_to_bv 8 0) (Z.to_nat n).

(* [comment removed for export] *)
Definition sym_len (VR : vranges) (n : expr) (z : zexp) : bool :=
  match zexp_of n with Some nz => zexp_eqb z nz && exact_ok VR nz | None => false end.

Lemma sym_len_sound0 : forall E VR ne n, vr_sound (uev E) VR -> sym_len VR ne n = true ->
  bv_unsigned (edenot E ne) = zv (uev E) n /\ 0 <= zv (uev E) n < two64.
Proof.
  intros E VR ne n HV H. unfold sym_len in H. destruct (zexp_of ne) as [nz|] eqn:Hn; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply zexp_eqb_eq in H1. subst nz.
  pose proof (exact_ok_sound _ VR n HV H2) as R. rewrite (zexp_of_unsigned E ne n Hn).
  unfold two64 in *. rewrite Z.mod_small by lia. lia.
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition mfact_ok (V : nat -> Z) (m : word -> option byte) (f : mfact) : Prop :=
  match f with
  | MCell a w v => rw_cells segs m (zv V a) [cellw w (zv V v)]
  | MZeroC a n => rw_cells segs m (zv V a) [CB (Z.to_nat n) (zeros n)]
  | MRo a w v => bytes_at segs m (zv V a) (word_to_le_bytes w (Z_to_bv 64 (zv V v)))
  | MZero a n => forall i, 0 <= i < n -> m (wa (zv V a + i)) = Some (Z_to_bv 8 0)
  | MFill a n c => forall i, 0 <= i < n -> m (wa (zv V a + i)) = Some (Z_to_bv 8 c)
  | MImg lo hi => forall i, lo <= i < hi -> m (wa i) = None
  | MWr a n => wr_at segs m (zv V a) n
  | MZeroS a n => forall i, 0 <= i < zv V n -> m (wa (zv V a + i)) = Some (Z_to_bv 8 0)
  | MWrS a n => wr_at segs m (zv V a) (zv V n)
  end.

Definition pfact_ok (V : nat -> Z) (f : pfact) : Prop :=
  match f with
  | PVar n lo hi => lo <= V n <= hi
  | PRange e lo hi => lo <= zv V e mod two64 <= hi
  | PDisj a1 n1 a2 n2 => zv V a1 + n1 <= zv V a2 \/ zv V a2 + n2 <= zv V a1
  | PDisjS a1 n1 a2 n2 => zv V a1 + zv V n1 <= zv V a2 \/ zv V a2 + zv V n2 <= zv V a1
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition addr_match (VR : vranges) (sa : saddr) (a : zexp) : bool :=
  match zexp_of (a_base sa) with
  | Some bz => zexp_eqb a (mkaddr bz (a_off sa)) && exact_ok VR bz
  | None => false
  end.

Definition val_match (e : expr) (v : zexp) : bool :=
  match zexp_of e with Some vz => zexp_eqb v vz | None => false end.

Definition lit_len (n : expr) (z : Z) : bool :=
  match n with ELit z' => Z.eqb z z' && (0 <=? z) && (z <? two64) | _ => false end.

(* [comment removed for export] *)
Definition covered (kn : list kentry) (sa : saddr) (n : Z) : bool :=
  existsb (fun K => match K with
                    | KWr sa2 (ELit n2) => expr_eqb (a_base sa) (a_base sa2) && (a_off sa2 <=? a_off sa)
                                           && (a_off sa + n <=? a_off sa2 + n2) && (0 <=? n2) && (n2 <? two64) && (0 <=? n)
                    | _ => false end) kn.

Definition mjustify (kn : list kentry) (VR : vranges) (HLO HHI : Z) (f : mfact) : bool :=
  existsb (fun K =>
    match f, K with
    | MCell a w v, KWord sa w' e =>   (* [comment removed for export] *)
        if Nat.eqb w w' && is_cellw w && addr_match VR sa a && val_match e v then covered kn sa (Z.of_nat w) else false
    | MZeroC a n, KZero sa ne => if lit_len ne n && addr_match VR sa a then covered kn sa n else false
    | MZeroC a n, KWord sa w (ELit 0) => if Z.eqb n (Z.of_nat w) && addr_match VR sa a then covered kn sa n else false
    | MRo a w v, KWord sa w' e => Nat.eqb w w' && addr_match VR sa a && val_match e v
    | MZero a n, KZero sa ne => lit_len ne n && addr_match VR sa a
    | MFill a n c, KFill sa ne c' => Z.eqb c c' && lit_len ne n && addr_match VR sa a
    | MImg lo hi, KImg lo' hi' => Z.eqb lo lo' && Z.eqb hi hi' && (HLO <=? lo) && (hi <=? HHI)
    | MWr a n, KWr sa ne => lit_len ne n && addr_match VR sa a
    | MZeroS a n, KZero sa ne => sym_len VR ne n && addr_match VR sa a
    | MWrS a n, KWr sa ne => sym_len VR ne n && addr_match VR sa a
    | _, _ => false
    end) kn.

Definition pjustify (kn : list kentry) (VR : vranges) (f : pfact) : bool :=
  existsb (fun K =>
    match f, K with
    | PVar n lo hi, KRange (EVar n') lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
    | PRange e lo hi, KRange e' lo' hi' => val_match e' e && Z.eqb lo lo' && Z.eqb hi hi'
    | PDisj a1 n1 a2 n2, KDisj sa1 ne1 sa2 ne2 =>
        lit_len ne1 n1 && lit_len ne2 n2 && addr_match VR sa1 a1 && addr_match VR sa2 a2
    | PDisjS a1 n1 a2 n2, KDisj sa1 ne1 sa2 ne2 =>
        sym_len VR ne1 n1 && sym_len VR ne2 n2 && addr_match VR sa1 a1 && addr_match VR sa2 a2
    | _, _ => false
    end) kn.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Sound.
Variable E : env.
Variable hidp : word -> bool.
Variable FULL : word -> option byte.
Variable KN : list kentry.
Variables HLO HHI : Z.
#[local] Abbreviation V := (uev E).
#[local] Abbreviation MR := (mrestrict hidp FULL).
Hypothesis KOK : know_ok segs E MR KN.
Hypothesis HID_rom : forall a, hidp a = true -> seg_rom segs a = None.
Hypothesis HULL_vis : forall a, HLO <= bv_unsigned a < HHI -> hidp a = false.

Let VRS : vr_sound V (var_ranges KN) := var_ranges_sound segs E MR KN KOK.

Lemma kn_In : forall K, In K KN -> kentry_ok segs E MR K.
Proof. intros K HK. exact (proj1 (Forall_forall _ _) KOK K HK). Qed.

Lemma lit_len_sound : forall ne n, lit_len ne n = true -> elenZ E ne = n /\ 0 <= n < two64.
Proof.
  intros ne n H. unfold lit_len in H. destruct ne; try discriminate.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3. subst.
  unfold elenZ. cbn [edenot]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, two64 in *.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma sym_len_sound : forall ne n, sym_len (var_ranges KN) ne n = true -> elenZ E ne = zv V n /\ 0 <= zv V n < two64.
Proof. intros ne n H. unfold elenZ. exact (sym_len_sound0 E _ ne n VRS H). Qed.

Lemma addr_match_sound : forall sa a, addr_match (var_ranges KN) sa a = true -> zv V a = estart E sa.
Proof.
  intros sa a H. unfold addr_match in H. destruct (zexp_of (a_base sa)) as [bz|] eqn:Hb; [|discriminate].
  apply andb_prop in H as [H1 H2]. apply zexp_eqb_eq in H1. subst a.
  rewrite zv_mkaddr. unfold estart. rewrite (zexp_of_unsigned E _ _ Hb).
  pose proof (exact_ok_sound V _ bz VRS H2). unfold two64 in *. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma val_match_sound : forall e v, val_match e v = true -> Z_to_bv 64 (zv V v) = edenot E e.
Proof.
  intros e v H. unfold val_match in H. destruct (zexp_of e) as [vz|] eqn:He; [|discriminate].
  apply zexp_eqb_eq in H. subst. apply zexp_of_sound. exact He.
Qed.

(* [comment removed for export] *)
Lemma MR_some : forall a b, MR a = Some b -> FULL a = Some b.
Proof. intros a b. unfold mrestrict. destruct (hidp a); [discriminate| auto]. Qed.

Lemma mrd_MR : forall a b, mrd segs MR a = Some b -> mrd segs FULL a = Some b.
Proof.
  intros a b. unfold mrd, mrestrict. destruct (hidp a) eqn:Hh.
  - rewrite (HID_rom a Hh). discriminate.
  - destruct (FULL a); auto.
Qed.

Lemma rdn_MR : forall n a bs, rdn segs MR a n = Some bs -> rdn segs FULL a n = Some bs.
Proof.
  induction n as [|n IH]; intros a bs H; [exact H|].
  rewrite rdn_unfold in H |- *. fold (mrd segs MR a) in H. 
  change (match MR a with Some b => Some b | None => seg_rom segs a end) with (mrd segs MR a) in H.
  destruct (mrd segs MR a) as [b|] eqn:Hm; [|discriminate].
  rewrite (mrd_MR a b Hm). destruct (rdn segs MR (a + 1)%bv n) as [r|] eqn:Hr; [|discriminate].
  rewrite (IH _ _ Hr). exact H.
Qed.

Lemma wview_MR : forall a, wview segs MR a <> None -> wview segs FULL a <> None.
Proof.
  intros a. unfold wview, mrestrict. destruct (hidp a); destruct (FULL a); congruence.
Qed.

Lemma rdn_bytes_at : forall n A bs, 0 <= A -> A + Z.of_nat n <= two64 ->
  rdn segs FULL (wa A) n = Some bs -> bytes_at segs FULL A bs.
Proof.
  induction n as [|n IH]; intros A bs HA HB H.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; unfold two64 in *; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite rdn_unfold in H.
    change (match FULL (wa A) with Some b => Some b | None => seg_rom segs (wa A) end) with (mrd segs FULL (wa A)) in H.
    destruct (mrd segs FULL (wa A)) as [b|] eqn:Hm; [|discriminate].
    destruct (rdn segs FULL (wa A + 1)%bv n) as [r|] eqn:Hr; [|discriminate]. injection H as <-.
    rewrite wa_succ in Hr.
    assert (HB' : A + 1 + Z.of_nat n <= two64) by lia.
    pose proof (rdn_length _ _ _ _ _ Hr) as Hlen.
    destruct (IH (A + 1) r ltac:(lia) HB' Hr) as (_ & _ & IHr).
    split; [lia|]. split; [cbn [length]; rewrite Hlen; unfold two64 in HB; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hm.
    + replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IHr. cbn in Hi. lia.
Qed.

Lemma covered_sound : forall sa n, covered KN sa n = true ->
  forall i, 0 <= i < n -> wview segs FULL (wa (estart E sa + i)) <> None.
Proof.
  intros sa n H i Hi. unfold covered in H. apply existsb_exists in H as (K & HK & HKm).
  destruct K; try discriminate. destruct n0; try discriminate.
  repeat (apply andb_prop in HKm as [HKm ?]).
  apply Z.leb_le in H3. apply Z.leb_le in H2. apply Z.leb_le in H1. apply Z.ltb_lt in H0. apply Z.leb_le in H.
  pose proof (kn_In _ HK) as [Hfl Hst]. cbn [kentry_ok] in Hfl, Hst.
  assert (Elen : elenZ E (ELit z) = z).
  { unfold elenZ. cbn [edenot]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, two64 in *. apply Z.mod_small. lia. }
  rewrite Elen in Hst, Hfl.
  assert (Eb : estart E sa = estart E a + (a_off sa - a_off a)).
  { unfold estart. apply expr_eqb_eq in HKm. rewrite HKm. lia. }
  specialize (Hst (a_off sa - a_off a + i) 1%nat ltac:(lia) ltac:(cbn; lia)).
  apply wview_MR. cbn [RiscvSemantics.store_ok] in Hst.
  replace (estart E sa + i) with (estart E a + (a_off sa - a_off a + i)) by lia.
  destruct (wview segs MR _); [discriminate| discriminate Hst].
Qed.

Lemma word_to_le_bytes_zero : forall w, word_to_le_bytes w (Z_to_bv 64 0) = zeros (Z.of_nat w).
Proof.
  intros w. unfold word_to_le_bytes, zeros. rewrite Nat2Z.id. rewrite Z_to_bv_unsigned. change (bv_wrap 64 0) with 0.
  induction w as [|w IH]; [reflexivity|]. cbn [Z_to_le_bytes repeat]. rewrite Z.shiftr_0_l. f_equal. exact IH.
Qed.

Lemma cellw_bytes : forall w z, is_cellw w = true ->
  cbytes (cellw w z) = word_to_le_bytes w (Z_to_bv 64 z) /\ csize (cellw w z) = w /\ cell_wf (cellw w z).
Proof.
  intros w z Hw. unfold is_cellw in Hw.
  destruct w as [|[|[|[|[|[|[|[|[|w]]]]]]]]]; try discriminate; cbn -[Z_to_bv word_to_le_bytes le8 le4 le2];
    repeat split; try reflexivity.
  (* [comment removed for export] *) unfold word_to_le_bytes. cbn [Z_to_le_bytes]. f_equal.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.mod_mod_divide; [reflexivity|]. exists (2 ^ 56). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma mjustify_sound : forall f, mjustify KN (var_ranges KN) HLO HHI f = true -> mfact_ok V FULL f.
Proof.
  intros f H. unfold mjustify in H. apply existsb_exists in H as (K & HK & HKm).
  pose proof (kn_In K HK) as KOKK.
  destruct f; destruct K; try discriminate; cbn [kentry_ok] in KOKK; cbn [mfact_ok].
  - (* [comment removed for export] *)
    match type of HKm with (if ?c then _ else _) = true => destruct c eqn:HKc; [|discriminate HKm]; rename HKm into H; rename HKc into HKm end.
    repeat (apply andb_prop in HKm as [HKm ?]). apply Nat.eqb_eq in HKm. subst w0.
    pose proof (addr_match_sound _ _ H1) as Ea. pose proof (val_match_sound _ _ H0) as Ev.
    destruct KOKK as (Hw & Hfl & Hrd). pose proof (flat_u _ _ _ Hfl) as Hu. destruct Hfl as (F1 & F2 & F3 & F4).
    pose proof (cellw_bytes w (zv V v) H2) as (Cb & Cs & Cwf).
    split.
    + split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb, Ev, Ea.
      apply (rdn_bytes_at w); [lia| unfold two64; lia|]. apply rdn_MR. unfold wa. rewrite <- Hu, Z_to_bv_bv_unsigned. exact Hrd.
    + cbn [cells_size]. rewrite Cs, Nat.add_0_r, Ea. split; [lia|]. split; [unfold two64 in *; lia|].
      apply covered_sound. exact H.
  - (* [comment removed for export] *)
    destruct v; try discriminate. destruct z; try discriminate.
    match type of HKm with (if ?c then _ else _) = true => destruct c eqn:HKc; [|discriminate HKm]; rename HKm into H; rename HKc into HKm end.
    repeat (apply andb_prop in HKm as [HKm ?]). apply Z.eqb_eq in HKm. subst n.
    pose proof (addr_match_sound _ _ H0) as Ea.
    destruct KOKK as (Hw & Hfl & Hrd). pose proof (flat_u _ _ _ Hfl) as Hu. destruct Hfl as (F1 & F2 & F3 & F4).
    split.
    + split; [cbn; split; [unfold zeros; rewrite repeat_length; reflexivity| exact I]|].
      cbn [cells_bytes cbytes]. rewrite app_nil_r, Ea, <- word_to_le_bytes_zero.
      apply (rdn_bytes_at w); [lia| unfold two64; lia|]. apply rdn_MR. unfold wa. rewrite <- Hu, Z_to_bv_bv_unsigned. exact Hrd.
    + cbn [cells_size csize]. rewrite Nat.add_0_r, Nat2Z.id, Ea. split; [lia|]. split; [unfold two64 in *; lia|].
      apply covered_sound. exact H.
  - (* [comment removed for export] *)
    match type of HKm with (if ?c then _ else _) = true => destruct c eqn:HKc; [|discriminate HKm]; rename HKm into H; rename HKc into HKm end.
    repeat (apply andb_prop in HKm as [HKm ?]). apply lit_len_sound in HKm as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ H0) as Ea. destruct KOKK as (Hfl & Hz). destruct Hfl as (F1 & F2 & F3 & F4).
    split.
    + split; [cbn; split; [unfold zeros; rewrite repeat_length; reflexivity| exact I]|].
      cbn [cells_bytes cbytes]. rewrite app_nil_r, Ea. split; [lia|]. split; [unfold zeros; rewrite repeat_length, Z2Nat.id by lia; unfold two64 in *; lia|].
      intros i Hi. unfold zeros in Hi |- *. rewrite repeat_length in Hi.
      rewrite (nth_error_repeat (Z_to_bv 8 0) Hi). unfold mrd, wa. rewrite (MR_some _ _ (Hz (Z.of_nat i) ltac:(lia))). reflexivity.
    + cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id, Ea by lia. split; [lia|]. split; [unfold two64 in *; lia|].
      apply covered_sound. exact H.
  - (* [comment removed for export] *)
    repeat (apply andb_prop in HKm as [HKm ?]). apply Nat.eqb_eq in HKm. subst w0.
    pose proof (addr_match_sound _ _ H0) as Ea. pose proof (val_match_sound _ _ H) as Ev.
    destruct KOKK as (Hw & Hfl & Hrd). pose proof (flat_u _ _ _ Hfl) as Hu. destruct Hfl as (F1 & F2 & F3 & F4).
    rewrite Ev, Ea. apply (rdn_bytes_at w); [lia| unfold two64; lia|]. apply rdn_MR. unfold wa. rewrite <- Hu, Z_to_bv_bv_unsigned. exact Hrd.
  - (* [comment removed for export] *)
    apply andb_prop in HKm as [HKm Ha]. apply lit_len_sound in HKm as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ Ha) as Ea. destruct KOKK as (Hfl & Hz). rewrite Ea.
    intros i Hi. apply MR_some. unfold wa. apply Hz. lia.
  - (* [comment removed for export] *)
    repeat (apply andb_prop in HKm as [HKm ?]). apply Z.eqb_eq in HKm. subst c0.
    apply lit_len_sound in H0 as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ H) as Ea. destruct KOKK as (Hfl & Hz). rewrite Ea.
    intros i Hi. apply MR_some. unfold wa. apply Hz. lia.
  - (* [comment removed for export] *)
    repeat (apply andb_prop in HKm as [HKm ?]). apply Z.eqb_eq in HKm. apply Z.eqb_eq in H1. subst lo0 hi0.
    apply Z.leb_le in H0. apply Z.leb_le in H. destruct KOKK as (K1 & K2 & K3).
    intros i Hi. specialize (K3 i Hi). unfold mrestrict in K3.
    rewrite (HULL_vis (Z_to_bv 64 i)) in K3; [exact K3|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
    rewrite Z.mod_small by lia. lia.
  - (* [comment removed for export] *)
    apply andb_prop in HKm as [HKm Ha]. apply lit_len_sound in HKm as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ Ha) as Ea. destruct KOKK as (Hfl & Hst). destruct Hfl as (F1 & F2 & F3 & F4). rewrite Ea.
    split; [lia|]. split; [unfold two64 in *; lia|]. intros i Hi.
    specialize (Hst i 1%nat ltac:(lia) ltac:(cbn; lia)). apply wview_MR. cbn [RiscvSemantics.store_ok] in Hst.
    destruct (wview segs MR _); [discriminate| discriminate Hst].
  - (* [comment removed for export] *)
    apply andb_prop in HKm as [HKm Ha]. apply sym_len_sound in HKm as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ Ha) as Ea. destruct KOKK as (Hfl & Hz). rewrite Ea.
    intros i Hi. apply MR_some. unfold wa. apply Hz. lia.
  - (* [comment removed for export] *)
    apply andb_prop in HKm as [HKm Ha]. apply sym_len_sound in HKm as [En Hn]. rewrite En in KOKK.
    pose proof (addr_match_sound _ _ Ha) as Ea. destruct KOKK as (Hfl & Hst). destruct Hfl as (F1 & F2 & F3 & F4). rewrite Ea.
    split; [lia|]. split; [unfold two64 in *; lia|]. intros i Hi.
    specialize (Hst i 1%nat ltac:(lia) ltac:(cbn; lia)). apply wview_MR. cbn [RiscvSemantics.store_ok] in Hst.
    destruct (wview segs MR _); [discriminate| discriminate Hst].
Qed.

Lemma pjustify_sound : forall f, pjustify KN (var_ranges KN) f = true -> pfact_ok V f.
Proof.
  intros f H. unfold pjustify in H. apply existsb_exists in H as (K & HK & HKm).
  pose proof (kn_In K HK) as KOKK.
  destruct f; destruct K; try discriminate; cbn [kentry_ok] in KOKK; cbn [pfact_ok].
  - destruct e; try discriminate. repeat (apply andb_prop in HKm as [HKm ?]).
    apply Nat.eqb_eq in HKm. apply Z.eqb_eq in H0. apply Z.eqb_eq in H. subst. unfold uev. exact KOKK.
  - repeat (apply andb_prop in HKm as [HKm ?]). apply Z.eqb_eq in H0. apply Z.eqb_eq in H. subst.
    pose proof (val_match_sound _ _ HKm) as Ev. rewrite <- Ev, Z_to_bv_unsigned in KOKK. exact KOKK.
  - repeat (apply andb_prop in HKm as [HKm ?]).
    apply lit_len_sound in HKm as [E1 _]. apply lit_len_sound in H1 as [E2 _].
    rewrite (addr_match_sound _ _ H0), (addr_match_sound _ _ H). rewrite E1, E2 in KOKK. exact KOKK.
  - (* [comment removed for export] *)
    repeat (apply andb_prop in HKm as [HKm ?]).
    apply sym_len_sound in HKm as [E1 _]. apply sym_len_sound in H1 as [E2 _].
    rewrite (addr_match_sound _ _ H0), (addr_match_sound _ _ H). rewrite E1, E2 in KOKK. exact KOKK.
Qed.

Theorem export_sound : forall MF PF,
  forallb (mjustify KN (var_ranges KN) HLO HHI) MF = true ->
  forallb (pjustify KN (var_ranges KN)) PF = true ->
  Forall (mfact_ok V FULL) MF /\ Forall (pfact_ok V) PF.
Proof.
  intros MF PF HM HP. split.
  - apply Forall_forall. intros f Hf. apply mjustify_sound. exact (proj1 (forallb_forall _ _) HM f Hf).
  - apply Forall_forall. intros f Hf. apply pjustify_sound. exact (proj1 (forallb_forall _ _) HP f Hf).
Qed.

End Sound.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma mfacts_nth : forall V m (l : list mfact) k f,
  Forall (mfact_ok V m) l -> nth_error l k = Some f -> mfact_ok V m f.
Proof. intros V m l k f HF Hk. exact (proj1 (Forall_forall _ _) HF f (nth_error_In l k Hk)). Qed.

Lemma pfacts_nth : forall V (l : list pfact) k f,
  Forall (pfact_ok V) l -> nth_error l k = Some f -> pfact_ok V f.
Proof. intros V l k f HF Hk. exact (proj1 (Forall_forall _ _) HF f (nth_error_In l k Hk)). Qed.

(* [comment removed for export] *)
Definition mfact_eqb (f g : mfact) : bool :=
  match f, g with
  | MCell a w v, MCell a' w' v' => zexp_eqb a a' && Nat.eqb w w' && zexp_eqb v v'
  | MZeroC a n, MZeroC a' n' => zexp_eqb a a' && Z.eqb n n'
  | MRo a w v, MRo a' w' v' => zexp_eqb a a' && Nat.eqb w w' && zexp_eqb v v'
  | MZero a n, MZero a' n' => zexp_eqb a a' && Z.eqb n n'
  | MFill a n c, MFill a' n' c' => zexp_eqb a a' && Z.eqb n n' && Z.eqb c c'
  | MImg lo hi, MImg lo' hi' => Z.eqb lo lo' && Z.eqb hi hi'
  | MWr a n, MWr a' n' => zexp_eqb a a' && Z.eqb n n'
  | MZeroS a n, MZeroS a' n' => zexp_eqb a a' && zexp_eqb n n'
  | MWrS a n, MWrS a' n' => zexp_eqb a a' && zexp_eqb n n'
  | _, _ => false
  end.

Lemma mfact_eqb_eq : forall f g, mfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat match goal with K : (_ && _) = true |- _ => apply andb_prop in K as [? K] end;
    repeat match goal with
           | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
           | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
           | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K end; subst; reflexivity.
Qed.

Lemma mfact_find : forall V m (l : list mfact) f,
  Forall (mfact_ok V m) l -> existsb (mfact_eqb f) l = true -> mfact_ok V m f.
Proof.
  intros V m l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply mfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

(* [comment removed for export] *)
Lemma mimg_cover : forall V m l lo hi,
  Forall (mfact_ok V m) l ->
  existsb (fun f => match f with MImg lo' hi' => (lo' <=? lo) && (hi <=? hi') | _ => false end) l = true ->
  forall i, lo <= i < hi -> m (wa i) = None.
Proof.
  intros V m l lo hi HF HE i Hi. apply existsb_exists in HE as (f & Hin & Hf).
  destruct f; try discriminate. apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (proj1 (Forall_forall _ _) HF _ Hin) as K. cbn in K. apply K. lia.
Qed.

Lemma mwr_find : forall V m l a n,
  Forall (mfact_ok V m) l ->
  existsb (fun f => match f with MWr a' n' => zexp_eqb a' a && (n' =? n) | _ => false end) l = true ->
  wr_at segs m (zv V a) n.
Proof.
  intros V m l a n HF HE. apply existsb_exists in HE as (f & Hin & Hf).
  destruct f; try discriminate. apply andb_prop in Hf as [H1 H2]. apply zexp_eqb_eq in H1. apply Z.eqb_eq in H2. subst.
  exact (proj1 (Forall_forall _ _) HF _ Hin).
Qed.

(* [comment removed for export] *)
Lemma mzero_rw_cells : forall m A n,
  (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) -> wr_at segs m A n -> 0 <= n ->
  rw_cells segs m A [CB (Z.to_nat n) (zeros n)].
Proof.
  intros m A n Hz (W1 & W2 & W3) Hn. split.
  - split; [cbn; split; [unfold zeros; rewrite repeat_length; reflexivity| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [unfold zeros; rewrite repeat_length, Z2Nat.id by lia; lia|].
    intros i Hi. unfold zeros in Hi |- *. rewrite repeat_length in Hi. rewrite (nth_error_repeat (Z_to_bv 8 0) Hi).
    unfold mrd. rewrite (Hz (Z.of_nat i) ltac:(lia)). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. exact W3.
Qed.

(* [comment removed for export] *)
Lemma overlay_zero_rw : forall m lo n,
  0 <= lo -> lo + n <= two64 -> 0 <= n ->
  (forall i, 0 <= i < n -> m (wa (lo + i)) = Some (Z_to_bv 8 0)) ->
  wr_at segs m lo n /\ rw_cells segs m lo [CB (Z.to_nat n) (zeros n)].
Proof.
  intros m lo n Hlo Hhi Hn Hz.
  assert (W : wr_at segs m lo n).
  { split; [lia|]. split; [unfold two64 in Hhi; lia|]. intros i Hi. unfold wview. rewrite (Hz i Hi). discriminate. }
  split; [exact W|]. apply mzero_rw_cells; assumption.
Qed.

(* [comment removed for export] *)
Lemma wr_at_stk : forall m lo hi,
  wr_at segs m lo (hi - lo) -> (forall a, lo <= a < hi -> find_segment segs a 1 = None) -> stk segs m lo hi.
Proof.
  intros m lo hi (W1 & W2 & W3) Hseg. split; [lia|]. split; [lia|]. intros a Ha.
  specialize (W3 (a - lo) ltac:(lia)). replace (lo + (a - lo)) with a in W3 by lia. split; [exact W3|].
  unfold wview in W3. unfold mrd. destruct (m (wa a)) as [b|] eqn:Hm; [exists b; reflexivity|].
  rewrite wa_unsigned in W3 by lia. rewrite (Hseg a Ha) in W3. congruence.
Qed.

End WithSegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ivZ (iv : word * word) : Z * Z := (bv_unsigned (fst iv), bv_unsigned (snd iv)).

(* [comment removed for export] *)
Definition in_ivs (z : Z) (l : list (word * word)) : Prop :=
  exists iv, In iv l /\ bv_unsigned (fst iv) <= z < bv_unsigned (fst iv) + bv_unsigned (snd iv).

(* [comment removed for export] *)
Definition ivs_sep (l : list (word * word)) : Prop :=
  forall i j p q, (i < j)%nat -> nth_error l i = Some p -> nth_error l j = Some q ->
    bv_unsigned (fst p) + bv_unsigned (snd p) <= bv_unsigned (fst q)
    \/ bv_unsigned (fst q) + bv_unsigned (snd q) <= bv_unsigned (fst p).

Fixpoint ivs_sum (l : list (word * word)) : Z :=
  match l with [] => 0 | iv :: r => bv_unsigned (snd iv) + ivs_sum r end.

(* [comment removed for export] *)
Definition pagedown (z : Z) : Z := z / 4096 * 4096.
Definition pageup (z : Z) : Z := (z + 4095) / 4096 * 4096.

(* [comment removed for export] *)
Definition allow_of (shoff : Z) (V : nat -> Z) (vis : list (zexp * zexp)) : list (Z * Z) :=   (* [comment removed for export] *)
  flat_map (fun bn : zexp * zexp => let b := zv V (fst bn) in let n := zv V (snd bn) in
              [(pagedown b, pageup (b + n)); (pagedown (shoff + b / 8), pageup (shoff + (b + n) / 8))]) vis.

(* [comment removed for export] *)
Definition aallowed (A : list (Z * Z)) (p : word) : Prop :=
  exists iv, In iv A /\ fst iv <= bv_unsigned p /\ bv_unsigned p + 4096 <= snd iv.

Fixpoint ivz_bytes (A : list (Z * Z)) : Z :=
  match A with [] => 0 | iv :: r => (snd iv - fst iv) + ivz_bytes r end.

Definition ivz_wf (A : list (Z * Z)) : Prop :=
  Forall (fun iv => fst iv <= snd iv /\ fst iv mod 4096 = 0 /\ snd iv mod 4096 = 0) A.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Lemma allow_of_wf : forall shoff V vis,
  shoff mod 4096 = 0 -> Forall (fun bn => 0 <= zv V (snd bn)) vis -> ivz_wf (allow_of shoff V vis).
Proof.
  ltac2:(KReplay.run1z (kr_t_MainExport ()) [] "#%ivp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000NQ10pB100!s4$mS11g001MS12g001mS13Q13O2S14O1S15g003XS16Q!sd$42S17f2g004RS18g0050S19Q!s%Cg005US1:O1O1S1;O1S1<O1S1=O1!s$1S1>O1S1?O2g006:S1@O3g006XS1AQ14Q14g0079S1BQ1@g007US1Cf3g009<S1DQ!u4$f0O3S1EO2O2i202bnpB0120f1!sr$9Y!so%Q!sj$Q1Cf4Q1EO2S1FO2!sP%Q15Q1AQ12Q10Q10O2S1GQ1Gg00:<S1HQ1Bg00:WS1I!sG%!t?%JQ1D!s6/KO2Q1HQ!vZ$Q17Q1JQ1?O2Q1@O3!s<-K!s<,!u$%12iv!tV$1S1Lg00;4S1M!u#$G!uv%;QS1N!t^%<1S1O!tC%g00<QS1PQ1Cf5Q1I!v&/QO2S1RO1g00>>S1Sg00?iS1TQ1R!sU&!vL$S1UO1O4Q!t+$Q!t#'Q1PQ1Tf6g00@FS1V!s[$8Q!x0%WO2O2O1Q1S!sJ$Q1VQ1UQ!s='O4g00@cS1XQ1GO1S1YO3O3!wU&0O4O3i223vis!s9$2g00AC!tI$LO2!wH$GQ1LQ!ut-!ti7!x/$!uX$Z!tW'Q1ZQ1FO2S1[!uG=5!t{$ZQ!u:2!s=%[!u:-Q!u,/Q1XQ14O1O4O3e!t`$2!w0%!yK$!yi'6Q!zK+1!xF%Q!{#'!sK,8!w=&!z],!ujN9!uj&\!uj,\!s>&!x:&]!uq=:!uZ$\!uq3!s=%]!uq;f2O4!trP:!tr&^!tr,^!s>&!tr&_!tr=;!t[$^!tr3!s=%_!we=NQ14f4f3O3O4O3!#5A$!s+/i231lpB1123f0!x%69!x%+!t`$!x2$2f!x^$!x6:;!x6_<!vB&`!vB,`!s>&!vB&a!vB==!v'$`!vB3!s=%a!x6Ag00AdS1b!tw'!#3M+BES1c!si$Cf<f5O2S1d!#4S%!s'$!sB%T!s%$d!sK%4!ty%eQ18g00BbS1fQ!s%B!#8[%gO1S1h!#8V2O1S1i!t?+?O2O4S1j!u{4!tX&!ug&d!ug&S1k!t}9!sN&e!sN+lQ!t45m!wz@!v6'=!w}&n!v7;n!sL&!x3&o!t84!uC<>!s-$n!ts+p!uC:!sN%o!sN+q!t16!xd/3O4S1r!xg$CGS1sf=!sM$S1t!{1%f=O2S1u!{>'!sA$v!s4'7f?!s{%2!|Z/S1wg00D8S1x!un'Cf=f6O2!s/%5!th%y!th$S1z!tk&!sy%zO2Q!t/,!vW+Cf?f8!sg%?f7!sg%{!uQ,S1|!tR1Q1xQ1Cf>f7O2S1}!t10}O2S1~!t41Cf@f9O2S20!sv%21!sv3s!w,$|!sE&2!sx/22!u'07!xb1CfAf:O2S23!s2%9!u4$24!w_2!vg6!tC&21!tC&5!tC05!tC9CfBf;O2S26!s\&7!t,;g00DiS28Q23!sD$g00EJS29!#?m&?Q1@O3S2:O1S2;!s<&26!uK$cQ1?Q27O2Q17Q!t9&O2!#6X&g00EcS2<!s@'g00FJS2=!yY+2>Q1H!u1-CfCf<O2S2!yf%S2@O2Q2=Q2@!u-0g00FfS2AQ!sN&Q2=!tu&2S2BQ1H!s7'!sy$D!zz$2C!sy&D!vY%2D!sV$!sy-GMS2EQ!sN&Q2:!uv'!vk$Ef>O2S2F!vc&@!uY-H3S2GQ!sA'!s^,!tK$Ff!tC$H!sC&H!s^/YS2Ig00I5S2JQ!sI&S2KeQ2KQ28!yN,Gf!uO$L!s2%!u~$!yK-!wY+!sV+HfAO2S2M!s2%@!sV+S2N!w{,1VQ2N!vt&!x'$N!x'2Q2<!s;'Q!wn3!t8'IfBO2S2O!s2%A!t8-P!uD&Q!x/&Q!x/0Q2AQ!sI&Q!ww3!t&'JfCO2S2R!s2%B!t&-S!t&&T!x8&T!x80Q2EQ!sI&!x31!t#'KfDO2S2U!s2%C!t#-V!xL3Q2GQ!s<'!xG0!sr'LfEO2S2W!s2%D!sr-X!s\&X!sr,IQ2JQ!s?&S2YeQ2Y!xV$!}g'MfFO2S2Z!tT&?!xP5!sP'NfGO2S2[!sK,S2\!xJ1\!w7&!xJ$!s3'!xJ0!s;%!xJ4!t2'OfHO2S2]!t2/^!s-&_!xD&_!s~&!xD-!sI%!xD4!s|'PfIO2S2`!s|/a!s-&b!x>&b!x>5!sI%!x>1!sy'QfJO2S2c!sy/!#?y&!x81d!sl3!tg-RfKO2S2e!sl/f!sV&f!x23!s?%S2geQ2g!x2-!y,'SfLO2!s/%KO2O2S2h!#856!xH4!sf'TfM!sf%TfL!sf%i!sf2S2j!x^1j!s=$!x^&!s3'!x^0!s;%!x^:!tH'UfN!tH%UfM!tH%k!tH4l!s-&m!xt&m!t<&!xt-!sI%!xt:!t:'VfO!t:%VfN!t:%n!t:4o!s-&pO!y2%p!y25!sI%!y27!t7'WfP!t7%WfO!t7%!#AE2S2r!s3&!yH1r!t&3!u;4XfQ!t&%XfP!t&%s!t&4t!sl&t!y^3!s?%S2ueQ2uQ28f!~Z&!y-'f[!xS/f!~N%!xR$!s2+!xQ-!s:&!xP2f!~F%S2v!wu&v!s`&!wu+!sH&!wt2f!~X%S2w!wA&w!wA3!sH&!w@/f^!ve6!s;'!vd-f!#3@$f_!v01!s=&S2xeQ2xf4g00J^S2yg00K8S2zg00K^S2{!#?#&!uc$eS2|O1S2}!ul0!#3h$S2~!ul&~!sW&f;Q!sU$30!{m?`fYO2S31!s2%XO!#<a0!s'+S3!tQ$=Q32!t,'B!t,&3!#6T8afZO2S34!so45!so&5!so'I!so$!#<f8bf[!z3%bfZ!z3$36!#G',37!sr&7!sr'P!tc&8!#BM2cf\O2S39!s_&:!s_&:!s_&p-0p-!#KG$!s%>Ng00L?S3;g00LkS3<g00MWS3=!#P@$N@S3>!s1&iS3?!s1%OJS3@!#OO$2S3Ag00OhS3B!sC%PQS3CQ!s%Cg00Q0S3DO1O1S3EO1S3F!#P-%3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO2S3NO3Q!t?$Q3DO2S3OO3Q3<Q!u,$!s?'!t8%MO1S3PO1S3QO2S3R!sD'PO2S3SO3g00QOS3T!sb4DO1O2Q3O!sI$R;S3UO2S3V!wy%WQ1NQ3;!tB->!s+$A!sg'JO2S3XO3Q!ti8LO2S3Y!s4'KO2S3ZO3Q!t+'[!t+-OQ!tj'g00RgS3\!s1%SPS3]!x1$?!tu&!t1'X!t:1IO2!s71H!s7,!u'2GO2!vv,EO2O3!s$'Q3U!ti%^!ti'!s/+!t{+W!s/4[!sS4!s\~!s\IXQ3;O1!uO,!s$IQ11!s^$g00T9S3_!v?$!s+,g00TWS3`Q10f6O2f4Q!s2%:O2S3aO4f2!sT'!s=$8O2f5g00U5S3bQ10O1O4O4f1!sy/!sQ&7O2f:Q!sL+f3!sD09!sD1O4O4g00USS3c!s9$g00V1S3dg00VUS3e!s;'W@S3fg00W_S3gQ3gg00X?S3hg00X_S3iQ!sQ&Q3fQ!sG$Q!sB$YCS3j!sB;gS3k!v%%ZRS3l!zX$@O2S3mg00[5S3ng00[\S3o!sA$;O2S3p!t~$\?S3qO7S3rQ!t,9Q!t$$Q3pg00\_S3sQ!t-&?O2S3tO4Q3qO7O7S3ug00]FS3vQ3gO1Q3d!su9d!u;:]hS3w!sY9!tg@tg00^LS3xQ3m!t\'6S3yQ!tW+!se>g00_3S3z!sp$!v;%9!#6Z'{Q3tO3S3|Q3xg00_VS3}!sO$!sU%t!sX-9!#_c,3~!se$40O3Q3pO3!tc'8Q!v9Ci!uuVmQ3n!tW'!tQ&2S41!tC&S42!sfA41Q3sQ!x6/43Q!x1XQ!w9JQ!w40:O2S44!w/%45Q3xQ!w&9!#cd$!wb&1S46!u^%7O3Q41!w&dg00`9S48!sB7f<O6!uGB!xu'!td'9!vr2!vo~!vo$}!s+-!tZ%<O2S4:!s4&3~O2S4;O3!}q'iO2S4<O3S4=!w87{O3S4>Q49!zz~!zz7;!v\%?!zz+@Q!wY:=O6!vt~!vt%4:!v:644O3S4AQ4?!v:Od!v:[45!t3&!t1D!w-F!zN'S4B!su+42O8O8S4C!u:}3|!u:J!te-3r!te%D!vy~=!teV!udF{!y,+S4E!y2F!txF;!x#+F!su,!|~V45!wV2!sjW1Q!#<X-!u6Bp!sS0!#9U$GO8!s$9g00`]!st,hO2S4Hg00a?f0f2Q2yg00b1S4Ig00bQS4JO2Q16Q!s6$c1f0f2O2Q4JO3dg00c!#Hm$@f1O3O4S4Ki244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#z&$8i294__x!#r`$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x10!s5$@i2A4__p!t[%Ai2B4__p!t[%B!#PxH!#Qs%f3O2Q2=f!#nn$O2Q2:g00d<S4L!#VL$S4M!#_?'!sL&!#Y?'f;O2f5!#Y/,!s|+4!s|%!#TJ$O2S4NQ!sn/!s>%S4O!sq,<O2f6!sq0f>Q2=f;!tg'!sf,TQ1Tf;f:!#VG'!sj'7O2f=!t]7<O2S4PfA!sm-f=!s^,8O2f>!s^/!#U,$cf8!tK'1vQ4P!sD%!sJ3:!sJ-!t<%>!#sz2!sQ%!u,$?f>!u,&!sX&u!sQ5f!w&$!u2%cf<!w:&c!#y>&4QO!$4_+f>!$4V,f?!$4M'!s|/!s+b127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q2=!#Xx%ef^O2S4R!uE&!#mw%!#Z914R!sQ%]O2S4TO2S4U!#@5%!#m[$S4WO2!#c#+!s<+!#m&%4Y!s|&!sG+!t='!#aN$S4!#`p%4WQ4SQ4RQ4TQ17Q!s^+7Q!sH+XQ4Zf4fAf3fGf2fMf1fSfTfUfWf[OHi2C7__arithpB212Ci2D2H0!s2$Di2E2H6!s2$Ei2F3H12!s3$Fi2G3H18!s3$Gi2H3H24!s3$H!xh+!#]}%_fXO2S4!#b7%!u2%]!#_K/4\!sN%W!#_B5S4^O!$:}04!#nE&!$:}/4!#bL,O2O2ei2I3H2!to%Ii2J3H27!s3$Ji2K3H2!uK%Ki2L3H25!s3$L!u7%i2M3H23!s3$Mi2N3H2!uk%Ni2O3H21!s3$Oi2P3H2!vF%Pi2Q3H19!s3$Q!v3'R3H1!tB%Ri2S3H1!tB%Si2T3H1!tB%Ti2U3H1!vZ%Ui2V3H1!tI%V!s+$Fi2W3H1!tB%Wi2X3H1!tB%Xi2Y2H!tA%Yi2Z2H!uc%Zi2[2H!tF%[!s+$Ei2\2H!t>%\i2]2H!t=%]i2^2H!t<%^i2_2H!u^%_i2`2H!tA%`!s+$Di2a1H!s1$ai2b6__sat!tU%bi2c!s6%!sW%ci2d!s6%!ss%di2e!s6%!t7%ei2f!s6%!tS%f!yF'!$@r%Q1jO3S4_!$@s'!s7&`!xu3_!xu8`!xu2Q!$4#+mQ1rQ1tQ1wQ!$,]&!$/B%y!$/B%!}W&!#sh%!~/%4aO!$,U5f!s1%{!s_/!zn&b!$,M5}!sN$Q1~!sm'WO2S4c!s{,20!sp&!sa1sQ1cQ4b!t$&d!tf0dO!$,8;fB!sz$4!tl4!s',!ts6T!tT$Cf@f8!#;:$!$4n$!t>'eO2Q!u%/1TQ26Q1CfBf:!t4%W!s}9!t\&3!$3G&4f!u>0f!v~4fD!sW$?!sW+g!u%8s!ui+fC!sW$6!uf+!#3D+h!t:0h!vR:fE!sg$C!t@+i!se&j!vP<28Q!tf&!#wa+4i!#=&'Q4jO!#7+$!sq%!#w#0!s;&!$&'4fF!tW$F!tW+!$9X$S4l!#kU$4l!tZ0Q2AQ!sI&!$%s4fG!sr$H!sr+!#wC$S4n!v/%4n!#v?3!sI&!$%c1fH!so$L!so+!#ve%!#uw04!#v{3!tS$I!sb$M!sb+!$9\%4p!#uW1!s?&S4qeQ4qQ28Q2O!z>%!$3E+W!tA$S4rO1S4s!s<&2R!w;'W!t9$R!xt+7!s3,!#{D/!s;%Q!$3C%!}A$t!wN02!$Jx$S4u!w<&u!{C0Q2A!sI'!sk$!te$2S4v!wG'W!sk$W!sk&!#v3%4!#v33!sI'Q4r!w5,2!$JG$!#yt2Z!sP37Q2!$JZ$Q2[!#yB2!s?%S4xeQ4x!$2^'fP!}m']Q1CfOfGO!}m,!#3&,!$2d0fQ!s\'`Q1CfPfH!s\3S4y!{],1VQ4y!zb&!{e$y!{e7y!{e:Q1TfR!t>'cQ1CfQfI!t>5!$=v$S4{!we&{!{{5z!{{:Q1TfS!t0'eQ1CfRfJ!t05!$='%4}!x&&}!|95|!|97Q1TfT!x5$h!sw1~!|A8~!|A7Q1TfU!sj$i!sj05!#qS%50!x^2!s?&S51eQ51!|I$k!yE&!|3+n!|31!$C|&!y^$!s3'!|30!s;%Q!|$3q!yq%52!wA%5!#8E0!|$$!sI%Q!{u3s!s`&3!vq%53!{u5!sI%!{u01TQ1CfYfRO2!s/%QO2O2S5!#:z$!vn2!s<'!|4/!sg%ZfS!sg%ZfR!sg%5!sQ%55!vk3!s?%S56eQ56!$1G-f\!s-$Cf[fT!yF-?!s'0!$1=3f]!s\&\fU!s\6S57!|K05!#}?&Q17!s3,!w`/!s;&!$13:f^!t>&]fV!t>8!#Oz$S59!x0&!#~/$!x0/!sI&!$1%:f_!t0&^fW!t08!#P`$S5;O!xX%;!xX4!sI&!$0w7f`Q1VQ4\!t#6!#PY&!xc1<!sr3!ty-aQ1VQ31!sr6!#QC$Q5=!xn3!#Q\%5>eQ5>!$771fb!s1&34Q1CfafYO!#3A1!t1,!td&!$7=5f!s1$36!s^9S5?!y$1!$M#&!y$$!s3'!y$0!$F9&!$75;fd!u-'9Q1Cfcf[!u-=S5!$Gx%5A!y8&A!tB&!y8-!sI%!$7;=fe!s1'Cfdf]O!}3$df\!tF?B!s-&CO!yN%C!yN5!sI%!$7G:ff!yQ$U!t/;D!s3&!yV1D!sz3!u?1g!u?,ff_!u?%ff^!u??E!s3%5E!yr3!s?%S5FeQ5FQ28f!#Eu%!$7K'!#Do,1Vf!#Di&Q17f!#Du5f!#Dt7f!#F2$S5G!x,&G!s`&!x,+!sH&!$7K2!#EA%5H!wE&H!wE3!sH&!$7K/l!vq6!s;'!$7K-!#E/$fm!v01!s=&S5IeQ5IQ!$6v1!$XB$S5J!u?&J!v,'!$6o<fo!wt,nfg!wt%nffO!}]AS5K!t2&K!t2+!$6t7Tfp!s-$CfofhO!#8S9S5L!st&L!st&fIQ2yQ2zQ!$9f%!s\%4teS5M!$7?5Cfpf!ts$Cfpfh!u2+S5N!s~&N!si'!$7,2!uz$r!uz,qfj!sn%qfi!uz8S5O!sz&O!tz'WQ!tc5Cfrfk!tU+P!sY&P!su&f^!$9W6ft!vI&sfl!vI1S5!$O2%5!$O2'-0!s%+!yH$!s%S!$0`$!$4O/Q3\!s+$!#jV$8!$s-,>!$a5'!$4Y0!$7O-QO1S5RO1S5SO2S5!$7705R!$4c+!t3/!v<$UQ3R!sz,!sE$5UQ3S!s:,N!$5G3Y!sW6Z!s:,!sN%?!s+$@Q1<!u0%X!$5t+F!$5t-!$3,'!$5|%5V!v>-!tG15T!$8b:!u|$5SO1S5WO1S5XO2!us'W!$7>$!$8l$5Y!t'<!sp+5XO1S5Z!s]%!t;=ZO1S5[!uR%!t8%[!t80\!t8&!s/,!tJ'!uX+!s/,Y!sS4!s\~!s\~!s\~!s\~!s\~!s\~!s\~!s\~!s\T!$?[X!s$~!s$X!$A;&Q!$A63!$?{/@O2f8!$@A,!$AC&<O2!$A@-af6!s?&>O2!$A66!sy-AO2f9!sy-5!s>&=!sy$!$AJ0;O2f7!s2&?!t$%O4Q!$AG%!$5Tz!$3F$gO2S5]!$97?<O1!#6`$!s8$46O2S5^!$1~Nu!$3y~10Q3|!u6==!u1%!$?6N!$=`~!$,g'!t~;h!t~$!$=2e!$8R:C!$=,K1gO1O2S5_Q!$F<+WO2S5`O!$=8b!$F/U5`!$/{06S5a!y5J!w/$4?Q4;O3S5b!wC35`Q4:O3Q5_!w;|D!w;JfQ!$G+%5c!$AB~!$AB@5]!v-%4<O3S5d!vM,4>Q5c!$@k~!$@k'40!$6#&!vo:E!$@X]!yNK4?!y@79O3Q40!u|~!u|-7!u|BF!$CV~!$CV%!y&,9O3!xz-AQ47!#6SN!$Aa}5b!$<E'!t1B!srF!#53&S5e!v?J!wr%:!v%+!v'F!$C#Z4@!s_C!u+R9!u+N!vs^d!wg3!$CjF!$C=-!tIV5^!$BQ1!tI'!$B$;!s$3Q4HQ4KpB21!$3}%!$/D$!$?}$!$?u$!$?m$!$?e$:!$@K$!$@C$!$@;$!$@3$!$@'$!$?z&g5__x1!$?{$gi2h!s5$!$?|$hi2i!s5$!$AZ$ii2j!s5$!$A[$ji2k!s5$!$A\$ki2l!s5$!t^%li2m!s5$!tg%m!s+$A!s+$Bi2n4__p!s|%ni2o4__p!s{%o!#YKb!$>i'!#na+fA!$A$1!$@g-!$@]-B!$@]3!#[a$f!$n[$f!$nZ&!$AM/!%3T&!sk'CO2f7!sk0fFQ2=fB!#_$'rQ!$C-'5f!so'Tf?f<!sn,Wf>O2fD!sn1IQ2=fC!tS5T!se%@!#^b'!tZ':O2fE!uG7DO2S5gfLO2Q!tQ'fC!tJ,DO2fF!s^7EO2fO!tJ1fCfF!tB/=O2fGO!$Bv2!$A6$!$BK&A!$/=2!#_g$TfF!%,f%!$1&&fGO2S5h!sS7cf!$uZ'1vQ5g!vp'i!sM/fH!ss/K!tE:Q1TfG!sQ$1!#bO$!sk+5h!v;&G!$'L$5j!v&'cf!#k_&cfE!tW+!$Cg&F!sU$Q5jO!$0Q1!s+~!s+7!$D5`g!s+$h!s+$i!s+$j!s+$k!s+$!%I^$m!s+$!$D_%!s+$n!s+$o!$Dk+Tfv!#e'%ufnO2S5!#~#$S5lO2S5!#jl&!%Cs%!sZ%!sI+!%B`$!#gS2!sv%T!sM$CfufmO2S5pO2S5!#~%&r!x;&S5s!t-&t!sm/!sN+uO2Q1Vf!$~R$!#qP+!s\+!s?%S5w!sG3!u,'x!s-&!$+L%5uQ5tQ5oQ5nQ5lQ5kQ5rfvQ5pQ17!t4+7Q!sv+7Q!s`+vQ5xf=f6fCf5fIf4fOf3fUf2f[f1fafbfdfefffgfkfsOYpB212C!$@7$!s+$E!s+$F!s+$G!s+$Hi2p3H3!$@A$pi2q3H3!$Bl$q!{++!#m7%n!wg&mffO2S5z!#m:3S5{!#nq/n!wH'z!s]%eO!#ko6!sa&|O!$@U05!$-z$Q!$@U05|!s<,O!$FL$r3H4!u5%ri2s3H3!$D$$si2t3H3!$D%$ti2u3H3!$D&$u!uU%i2v3H3!#;e$vi2w3H3!#;x$wi2x3H3!$Bt$xi2y3H3!$C9$yi2z3H3!$CV$z!vQ'{3H2!tB%{!s+$I!s+$J!s+$!#<x$!$Gf%!s+$M!s+$N!s+$O!s+$P!s+$!$GC%!s+$R!s+$S!s+$T!s+$U!s+$!$Fx%!s+$W!s+$X!s+$!xW%Z!s+$!$FX%!s+$\!s+$]!s+$^!s+$_!s+$!$F:%!s+$a!s+$b!s+$c!s+$d!s+$e!s+$fi2|!$Ek$!vG%|i2}!s6%!y;%!#u-'!$E{'mO3S5}!$E{,!s7$~!xL3}!xL8~!xL2f0O6O6!%T{,!%T24d!%S{%e!%TS:k!sG&l!sG%!%Ue@n!sS&o!st;p!sG&q!%U'3S60f3O4!#`R$e!%W#56!%Xj%!%W|+5f4O!%Xw'ei2~2IH!ss$~i302HvpB0130i312Hn!s2$1i321r!s1$2i331!s<%3i341b!s1$4f1f0O2i351pi361zn2001135010121136136i371x!sU$7f2f0O7g00dYg00fDf4f3f2O3O1e!tK'82Hs!s2$!#Df$2i391V!s7$9i3:5shoff!s5$:o").
Qed.

(* [comment removed for export] *)
Lemma nodup_length_le : forall {X} (d : forall x y : X, {x = y} + {x <> y}) (l : list X), (length (nodup d l) <= length l)%nat.
Proof. intros X d l. induction l as [|x l IH]; cbn; [lia|]. destruct (in_dec d x l); cbn; lia. Qed.

Definition word_eq_dec : forall x y : word, {x = y} + {x <> y} := fun x y => bv_eq_dec 64 x y.

Definition pages_of (iv : Z * Z) : list word :=
  map (fun k => wa (fst iv + 4096 * Z.of_nat k)) (seq 0 (Z.to_nat ((snd iv - fst iv) / 4096))).

Lemma ivz_bytes_pages : forall A, ivz_wf A ->
  Z.of_nat (length (flat_map pages_of A)) = ivz_bytes A / 4096 /\ 0 <= ivz_bytes A /\ ivz_bytes A mod 4096 = 0.
Proof.
  intros A HW. induction HW as [|iv r Hiv HW IH]; cbn; [repeat split; reflexivity|].
  rewrite length_app, Nat2Z.inj_add. unfold pages_of at 1. rewrite length_map, length_seq.
  destruct IH as (IH1 & IH2 & IH3). destruct Hiv as (H1 & H2 & H3). rewrite IH1.
  rewrite Z2Nat.id by (apply Z.div_pos; lia). lia.
Qed.

Lemma aallowed_fin : forall A, ivz_wf A ->
  exists L : list word, List.NoDup L /\ Z.of_nat (length L) <= ivz_bytes A / 4096 /\
    forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed A p -> In p L.
Proof.
  intros A HW. exists (nodup word_eq_dec (flat_map pages_of A)).
  split; [apply NoDup_nodup|]. split.
  - pose proof (nodup_length_le word_eq_dec (flat_map pages_of A)). pose proof (ivz_bytes_pages A HW) as (E & _). lia.
  - intros p Hp (iv & Hin & Hlo & Hhi). apply nodup_In. apply in_flat_map. exists iv. split; [exact Hin|].
    pose proof (proj1 (Forall_forall _ _) HW iv Hin) as (W1 & W2 & W3). cbn in W1, W2, W3.
    unfold pages_of. apply in_map_iff. exists (Z.to_nat ((bv_unsigned p - fst iv) / 4096)).
    split.
    + rewrite Z2Nat.id by (apply Z.div_pos; lia). unfold wa.
      replace (fst iv + 4096 * ((bv_unsigned p - fst iv) / 4096)) with (bv_unsigned p) by nia. apply Z_to_bv_bv_unsigned.
    + apply in_seq. split; [lia|]. cbn. apply Z2Nat.inj_lt; try (apply Z.div_pos; lia). apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Fixpoint vis_match (VR : vranges) (ps : list (expr * expr)) (vis : list (zexp * zexp)) : bool :=
  match ps, vis with
  | [], [] => true
  | (eb, en) :: ps', (bz, n) :: vis' =>
      match zexp_of eb with
      | Some bz' => zexp_eqb bz bz' && exact_ok VR bz && sym_len VR en n && vis_match VR ps' vis'
      | None => false
      end
  | _, _ => false
  end.

Lemma vis_match_sound : forall E VR ps vis, vr_sound (uev E) VR -> vis_match VR ps vis = true ->
  Forall2 (fun (p : expr * expr) (bn : zexp * zexp) =>
             bv_unsigned (edenot E (fst p)) = zv (uev E) (fst bn) /\ bv_unsigned (edenot E (snd p)) = zv (uev E) (snd bn)
             /\ 0 <= zv (uev E) (snd bn)) ps vis.
Proof.
  intros E VR ps. induction ps as [|[eb en] ps IH]; intros [|[bz n] vis] HV H; cbn -[sym_len exact_ok zexp_eqb zexp_of] in H; try discriminate; [constructor|].
  destruct (zexp_of eb) as [bz'|] eqn:Hb; [|discriminate].
  repeat (apply andb_prop in H as [H ?]). apply zexp_eqb_eq in H. subst bz'.
  constructor; [|apply IH; assumption]. cbn. split; [|].
  - rewrite (zexp_of_unsigned E eb bz Hb). pose proof (exact_ok_sound _ VR bz HV H2). unfold two64 in *. apply Z.mod_small. lia.
  - pose proof (sym_len_sound0 E VR en n HV H1) as [E1 E2]. split; [exact E1| lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Inductive lentry : Type :=
| LMap (b : zexp) (n : Z) (k : mkind)     (* [comment removed for export] *)
| LFog (n : Z).                           (* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint ledger_den (V : nat -> Z) (l : list lentry) (maps : list (word * word)) : Prop :=
  match l with
  | [] => maps = []
  | LMap b n _ :: l' => exists maps', maps = (wa (zv V b), wa n) :: maps' /\ ledger_den V l' maps'
  | LFog n :: l' => ledger_den V l' maps
                    \/ exists iv maps', maps = iv :: maps' /\ bv_unsigned (snd iv) <= n /\ ledger_den V l' maps'
  end.

(* [comment removed for export] *)
Definition lentry_kind_ok (V : nat -> Z) (mo : Model) (e : lentry) : Prop :=
  match e with
  | LMap b n KNONE | LMap b n KNONELAZY => In (wa (zv V b), wa n) (vm_noaccess (m_vmmaps mo))
  | LMap b n KRWLAZY => forall a : word, zv V b <= bv_unsigned a < zv V b + n ->
                         ~ in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps mo))
                         /\ page_in_ranges (page_base a) (m_vm_lazy mo) = true
  | _ => True
  end.

Fixpoint ledger_xmatch (VR : vranges) (ms : list amap) (l : list lentry) : bool :=
  match ms, l with
  | [], [] => true
  | m :: ms', e :: l' =>
      (match e with
       | LMap b n k => negb (is_fog m) && mkind_eqb (am_kind m) k
                       && match zexp_of (am_base m) with Some bz => zexp_eqb b bz && exact_ok VR bz | None => false end
                       && lit_len (am_len m) n
       | LFog n => is_fog m && lit_len (am_len m) n
       end) && ledger_xmatch VR ms' l'
  | _, _ => false
  end.

Lemma in_ivs_APS : forall z l, APS.in_ivs z l = true <-> in_ivs z l.
Proof.
  intros z l. unfold APS.in_ivs, in_ivs. rewrite existsb_exists. split.
  - intros (iv & Hin & H). apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. exists iv. split; [exact Hin| lia].
  - intros (iv & Hin & H). exists iv. split; [exact Hin|]. apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
Qed.

Section LedgerSound.
Variable E : env.
Variable VR : vranges.
Hypothesis HV : vr_sound (uev E) VR.

Lemma lmap_match_den : forall m b n, 
  match zexp_of (am_base m) with Some bz => zexp_eqb b bz && exact_ok VR bz | None => false end = true ->
  lit_len (am_len m) n = true ->
  APS.amap_den E m = (wa (zv (uev E) b), wa n) /\ bv_unsigned (edenot E (am_base m)) = zv (uev E) b /\ bv_unsigned (edenot E (am_len m)) = n.
Proof.
  intros m b n Hb Hn. destruct (zexp_of (am_base m)) as [bz|] eqn:Ez; [|discriminate].
  apply andb_prop in Hb as [H1 H2]. apply zexp_eqb_eq in H1. subst bz.
  pose proof (exact_ok_sound _ VR b HV H2) as Hr. pose proof (zexp_of_sound E _ _ Ez) as Hs.
  unfold lit_len in Hn. destruct (am_len m) eqn:El; try discriminate.
  repeat (apply andb_prop in Hn as [Hn ?]). apply Z.eqb_eq in Hn. apply Z.leb_le in H0. apply Z.ltb_lt in H. subst z.
  unfold APS.amap_den. rewrite El, <- Hs. cbn [edenot]. unfold wa. split; [reflexivity|].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, two64 in *. cbn [Z.of_N]. rewrite !Z.mod_small by lia. lia.
Qed.

Lemma ledger_den_sound : forall ms l maps,
  ledger_xmatch VR ms l = true -> APS.maps_match E ms maps -> ledger_den (uev E) l maps.
Proof.
  induction ms as [|m ms IH]; intros [|e l] maps HX HM; cbn in HX; try discriminate; [exact HM|].
  apply andb_prop in HX as [He HX']. cbn [APS.maps_match] in HM. destruct e as [b n k|n]; cbn [ledger_den].
  - repeat (apply andb_prop in He as [He ?]). apply negb_true_iff in He. rewrite He in HM.
    destruct HM as (maps' & -> & HM'). destruct (lmap_match_den m b n H0 H) as (Ed & _ & _).
    exists maps'. rewrite Ed. split; [reflexivity| apply IH; assumption].
  - apply andb_prop in He as [Hf Hn]. rewrite Hf in HM.
    unfold lit_len in Hn. destruct (am_len m) eqn:El; try discriminate.
    repeat (apply andb_prop in Hn as [Hn ?]). apply Z.eqb_eq in Hn. apply Z.leb_le in H0. apply Z.ltb_lt in H. subst z.
    destruct HM as [HM | (iv & maps' & -> & Hsz & HM')].
    + left. apply IH; assumption.
    + right. exists iv, maps'. split; [reflexivity|]. split; [|apply IH; assumption].
      unfold APS.uE in Hsz. rewrite ?El in Hsz. cbn [edenot] in Hsz. rewrite Z_to_bv_unsigned in Hsz.
      unfold bv_wrap, bv_modulus, two64 in *. cbn [Z.of_N] in Hsz. rewrite Z.mod_small in Hsz by lia. exact Hsz.
Qed.

Lemma ledger_kinds_sound : forall ms l mo,
  ledger_xmatch VR ms l = true ->
  Forall (fun m => am_kind m = KNONE \/ am_kind m = KNONELAZY -> In (APS.amap_den E m) (vm_noaccess (m_vmmaps mo))) ms ->
  Forall (fun m => am_kind m = KRWLAZY ->
            forall a : word, bv_unsigned (edenot E (am_base m)) <= bv_unsigned a < bv_unsigned (edenot E (am_base m)) + bv_unsigned (edenot E (am_len m)) ->
              APS.in_ivs (bv_unsigned a) (vm_noaccess (m_vmmaps mo)) = false
              /\ page_in_ranges (page_base a) (m_vm_lazy mo) = true) ms ->
  Forall (lentry_kind_ok (uev E) mo) l.
Proof.
  induction ms as [|m ms IH]; intros [|e l] mo HX HN HK; cbn in HX; try discriminate; [constructor|].
  apply andb_prop in HX as [He HX']. inversion HN as [|m' ms' HN1 HNr]; subst. inversion HK as [|m' ms' HK1 HKr]; subst.
  constructor; [|apply IH; assumption].
  destruct e as [b n k|n]; cbn [lentry_kind_ok]; [|exact I].
  repeat (apply andb_prop in He as [He ?]). destruct (lmap_match_den m b n H0 H) as (Ed & Eb & En).
  assert (Hk : am_kind m = k) by (destruct (am_kind m), k; try reflexivity; discriminate H1).
  destruct k; try exact I.
  - intros a Ha. rewrite <- Eb, <- En in Ha. destruct (HK1 Hk a Ha) as [X Y]. split; [|exact Y].
    intros Hin. apply in_ivs_APS in Hin. congruence.
  - rewrite <- Ed. apply HN1. left. exact Hk.
  - rewrite <- Ed. apply HN1. right. exact Hk.
Qed.
End LedgerSound.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma reg_get_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 n,
  (1 <= n <= 31)%nat ->
  reg_get (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          (Z_to_bv 5 (Z.of_nat n))
  = nth n [w0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15; x16; x17; x18; x19; x20; x21; x22; x23; x24; x25; x26; x27; x28; x29; x30; x31] w0.
Proof. intros. do 32 (destruct n as [|n]; [reflexivity || lia|]). lia. Qed.

Lemma regs_ok_nth : forall E sr R, AX2S.regs_ok E sr R ->
  forall n, (1 <= n <= 31)%nat -> reg_get R (Z_to_bv 5 (Z.of_nat n)) = edenot E (nth n sr (ELit 0)).
Proof.
  intros E sr R H n Hn. unfold AX2S.regs_ok, AS.PropExec.getr, sr_get, ridx in H.
  specialize (H (Z_to_bv 5 (Z.of_nat n))).
  do 32 (destruct n as [|n]; [first [lia | exact H] |]). lia.
Qed.

Lemma is_x0_of_nat : forall n, (n < 32)%nat -> is_x0 (Z_to_bv 5 (Z.of_nat n)) = false -> (1 <= n <= 31)%nat.
Proof. intros n Hn H. destruct n as [|n]; [cbv in H; discriminate| lia]. Qed.

Lemma seps_ivs_sep : forall l, APS.seps l -> ivs_sep l.
Proof.
  intros l H. induction H as [|p l Hp Hs IH]; intros i j a b Hij Hi Hj.
  - destruct i; discriminate.
  - destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
    + injection Hi as <-. apply nth_error_In in Hj. pose proof (proj1 (Forall_forall _ _) Hp b Hj) as X.
      unfold APS.iv_disjoint in X. exact X.
    + eapply IH; [|exact Hi|exact Hj]. lia.
Qed.

Lemma Forall2_Forall_r : forall {A B} (P : A -> B -> Prop) (Q : B -> Prop) l1 l2,
  Forall2 P l1 l2 -> (forall a b, P a b -> Q b) -> Forall Q l2.
Proof. intros A B P Q l1 l2 H HQ. induction H; constructor; eauto. Qed.

Lemma allowA_allow_of : forall (A : atable) E (ps : list (expr * expr)) (vis : list (zexp * zexp)),
  Forall2 (fun (p : expr * expr) (bn : zexp * zexp) =>
             bv_unsigned (edenot E (fst p)) = zv (uev E) (fst bn) /\ bv_unsigned (edenot E (snd p)) = zv (uev E) (snd bn)
             /\ 0 <= zv (uev E) (snd bn)) ps vis ->
  flat_map (APS.allow1 A E) ps = allow_of (shadow_off A) (uev E) vis.
Proof.
  intros A E ps vis H. induction H as [|[eb en] [bz n] ps vis (H1 & H2 & H3) H IH]; [reflexivity|].
  cbn [flat_map allow_of]. cbn in H1, H2. unfold APS.allow1, APS.sh_lo, APS.sh_hi, APS.uE. cbn [fst snd].
  rewrite H1, H2. unfold allow_of in IH. cbn [flat_map] in IH. unfold APS.allow1, APS.sh_lo, APS.sh_hi, APS.uE in IH. rewrite IH. reflexivity.
Qed.

Lemma page_allowedb_aallowed : forall A p, page_allowedb A p = true -> aallowed A p.
Proof.
  intros A p H. unfold page_allowedb in H. apply existsb_exists in H as (iv & Hin & Hb).
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. exists iv. unfold page_size in H2. split; [exact Hin| lia].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint pvranges (l : list pfact) : vranges :=
  match l with
  | [] => []
  | PVar n lo hi :: r => (n, lo, hi) :: pvranges r
  | _ :: r => pvranges r
  end.

Lemma pvranges_sound : forall V l, (forall n, 0 <= V n < two64) -> Forall (pfact_ok V) l -> vr_sound V (pvranges l).
Proof.
  intros V l HV HF. split; [exact HV|]. induction HF as [|f r Hf HF IH]; cbn; [constructor|].
  destruct f; try exact IH. constructor; [exact Hf| exact IH].
Qed.

(* [comment removed for export] *)
Definition range_clear (S : list (Z * Z)) (VR : vranges) (bn : zexp * zexp) : bool :=   (* [comment removed for export] *)
  match zbnd VR (fst bn), zbnd VR (ZAdd (fst bn) (snd bn)) with
  | Some (lo, _), Some (_, hi) => forallb (fun s => (hi <=? fst s) || (snd s <=? lo)) S
  | _, _ => false
  end.

Lemma range_clear_sound : forall V VR S bn a, vr_sound V VR -> range_clear S VR bn = true ->
  (exists s, In s S /\ fst s <= a < snd s) -> ~ (zv V (fst bn) <= a < zv V (fst bn) + zv V (snd bn)).
Proof.
  intros V VR S bn a HV HC (s & Hs & Ha) Hin. unfold range_clear in HC.
  destruct (zbnd VR (fst bn)) as [[lo hi]|] eqn:Eb; [|discriminate].
  destruct (zbnd VR (ZAdd (fst bn) (snd bn))) as [[lo2 hi2]|] eqn:Eb2; [|discriminate].
  pose proof (zbnd_sound V VR (fst bn) lo hi HV Eb) as Hb.
  pose proof (zbnd_sound V VR (ZAdd (fst bn) (snd bn)) lo2 hi2 HV Eb2) as Hb2. cbn [zv] in Hb2.
  pose proof (proj1 (forallb_forall _ _) HC s Hs) as X. cbn in X. apply orb_prop in X as [X|X]; apply Z.leb_le in X; lia.
Qed.

Lemma Forall2_In_l : forall {A B} (R : A -> B -> Prop) l1 l2 x,
  Forall2 R l1 l2 -> In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  intros A B R l1 l2 x H. induction H as [|a b l1 l2 Hab H IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin]; [exists b; split; [left; reflexivity| exact Hab]|].
  destruct (IH Hin) as (y & Hy & HR). exists y. split; [right; exact Hy| exact HR].
Qed.

Lemma ledger_den_In : forall V l maps b n k,
  ledger_den V l maps -> In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  intros V l. induction l as [|e l IH]; intros maps b n k HD Hin; [destruct Hin|].
  destruct Hin as [->|Hin]; cbn in HD.
  - destruct HD as (maps' & -> & _). left. reflexivity.
  - destruct e as [b' n' k'|n'].
    + destruct HD as (maps' & -> & HD'). right. eapply IH; eauto.
    + destruct HD as [HD' | (iv & maps' & -> & _ & HD')]; [eapply IH; eauto| right; eapply IH; eauto].
Qed.

