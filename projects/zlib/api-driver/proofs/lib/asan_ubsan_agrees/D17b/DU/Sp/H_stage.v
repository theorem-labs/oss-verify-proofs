(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]

















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes DslState.   (* first: kit [byte] = Z must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fill. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_STAGE_BYTES : Z := AddrU.f_stage_bytes.
Definition U_MEMCPY : Z := AddrU.f_memcpy.
Definition STAGE_DEPTH : Z := 96.          (** own frame 48 + dsl_take's 48 (dsl_hget's 32) *)

(** clang's [b % 3] for a byte: q = (b * 171) >> 9 (= b / 3), then b - q - 2q, in 32-bit arithmetic *)
Lemma pick3_eq : forall b, 0 <= b < 256 ->
  Z.land ((bv_swrap 32 (((bv_swrap 32 (b - (Z.shiftr (((Z.land b 255) * 171) mod 18446744073709551616) 9))) mod 18446744073709551616)
                        - ((Z.shiftl (Z.shiftr (((Z.land b 255) * 171) mod 18446744073709551616) 9) 1) mod 18446744073709551616))) mod 18446744073709551616) 255
  = b mod 3.
Proof.
  intros b Hb.
  pose proof (byte_cases (fun r =>
    Z.land ((bv_swrap 32 (((bv_swrap 32 (r - (Z.shiftr (((Z.land r 255) * 171) mod 18446744073709551616) 9))) mod 18446744073709551616)
                        - ((Z.shiftl (Z.shiftr (((Z.land r 255) * 171) mod 18446744073709551616) 9) 1) mod 18446744073709551616))) mod 18446744073709551616) 255
    =? r mod 3) ltac:(vm_compute; reflexivity) b Hb) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

(** [remu] by a non-zero divisor *)
Lemma remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 -> mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

Lemma bytes_at_firstn : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _]. exact H.
Qed.
Lemma bytes_at_skipn : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

(** rl's memcpy contract over Z-valued argument registers *)
Definition memcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D S n : Z) (src : list BvBase.byte) (m : word -> option BvBase.byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option BvBase.byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(D, D + n)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' D [CB (Z.to_nat n) src] /\ bytes_at psegs m' S src.

Lemma memcpy_specZ : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (D S n : Z) (m : word -> option BvBase.byte) (src junk : list BvBase.byte),
  bytes_at psegs m S src -> Z.of_nat (length src) = n ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] -> (S + n <= D \/ D + n <= S) -> S < 2^64 -> D < 2^64 -> n < 2^64 ->
  mem_inv psegs m ->
  evt psegs (memcpy_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D S n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 U_MEMCPY) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP SB DB NB MI. unfold U_MEMCPY.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B1. pose proof (rw_cells_bound _ _ _ _ DST) as B2. cbn [cells_size csize Nat.add] in B2.
  eapply evt_mono.
  { eapply (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)) with (junk := junk);
      rewrite ?unsigned_lit by lia; [exact SRC | lia | exact DST | exact SEP | exact MI]. }
  cbv beta. intros ms' PO. destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & DC & SC).
  assert (Hn : 0 <= n < 2^64) by lia. assert (HD : 0 <= D < 2^64) by lia. assert (HS0 : 0 <= S < 2^64) by lia.
  rewrite (unsigned_lit n Hn) in MU, DC. rewrite (unsigned_lit D HD) in MU, DC. rewrite (unsigned_lit S HS0) in SC.
  unfold memcpy_postZ. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact DC| exact SC].
Qed.

(* ================================================================= *)
(** ** the pure result *)
(* ================================================================= *)
(** the filler source from record [vc]: n = u16 mod (cap + 1) bytes of dsl_fill *)
Definition fill_src (vc : vmc) (payload : list BvBase.byte) (cap : Z) : list BvBase.byte * vmc :=
  let n := (u16_val vc payload) mod (cap + 1) in
  let vc' := set_pc vc (u16_pc vc payload) in
  if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc'))).

(** the literal source: [take_w] bytes of the payload at the cursor after the u16 *)
Definition take_src (vc : vmc) (payload : list BvBase.byte) (cap : Z) : list BvBase.byte * vmc :=
  (firstn (Z.to_nat (take_w vc payload cap)) (skipn (Z.to_nat (u16_pc vc payload)) payload), take_vmc vc payload cap).

Definition stage_res (v : vmc) (payload : list BvBase.byte) (cap kind : Z) (hsrc : list BvBase.byte) : list BvBase.byte * vmc :=
  let pick := (u8_val v payload) mod 3 in
  let v1 := set_pc v (u8_pc v) in
  if pick =? 1 then take_src v1 payload cap
  else if pick =? 2 then fill_src v1 payload cap
  else
    let v2 := set_pc v1 (u8_pc v1) in
    match hget_res v1 payload kind with
    | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
    | None => fill_src v2 payload cap
    end.

Section Proof.
  Variables (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA D : Z) (v : vmc) (payload : list BvBase.byte) (cap kind lo : Z) (junk : list BvBase.byte)
            (hsrc : list BvBase.byte) (m : word -> option BvBase.byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis HC : 1 <= cap <= 65535.
  Hypothesis SP8 : sp mod 8 = 0.
  Hypothesis LO : lo + STAGE_DEPTH <= sp.
  Hypothesis SEPV : sp <= vA.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis DP : 0 < D.
  Hypothesis DSV : D + cap <= vA \/ vA + VSIZE <= D.
  Hypothesis DSS : D + cap <= lo \/ sp <= D.
  Hypothesis DSP : D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D.
  Definition stageW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 96, sp)].

  (** the post: a0 = the count, [staged] at dst followed by the rest of the buffer, V = [vf] *)
  Definition stage_post (staged : list BvBase.byte) (vf : vmc) : machine_state -> Prop :=
    fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list BvBase.byte) (m' : word -> option BvBase.byte),
      ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
               F (ret_pc x1) fc None m' (seg_rom psegs)
      /\ munch stageW m m' /\ wmono psegs m m' /\ mem_inv psegs m'
      /\ VAT psegs m' vA vf /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
      /\ rw_cells psegs m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

  (** *** the epilogue        : a0 = s3 ; reload ; release ; ret — over the final memory *)
  Lemma stage_epilogue : forall (staged junk' : list BvBase.byte) (vf : vmc) (mc : word -> option BvBase.byte) (c0 : list BvBase.byte)
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    VAT psegs mc vA vf -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'] ->
    munch stageW m mc -> wmono psegs m mc ->
    evt psegs (stage_post staged vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 (Z.of_nat (length staged))) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0x100))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros V PB MI ST FR DCf MU WM. unfold stageW, STAGE_DEPTH in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : sp + -48 <= 2^64) by (destruct ST as (? & ? & _); assumption).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. unfold stage_post. do 16 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [exact V|]. split; [exact PB|]. split; [exact ST| exact DCf].
  Qed.

  (** *** the copy tail        : a0 = dst ; a2 = k ; jal memcpy ; epilogue — [src] (k bytes at S) lands at dst *)
  Lemma stage_copy : forall (src junkc : list BvBase.byte) (k S : Z) (vf : vmc) (mc : word -> option BvBase.byte) (c0 : list BvBase.byte)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    VAT psegs mc vA vf -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    bytes_at psegs mc S src -> Z.of_nat (length src) = k -> 0 <= k <= cap ->
    (S + k <= D \/ D + cap <= S) -> S < 2^64 ->
    munch stageW m mc -> wmono psegs m mc ->
    evt psegs (stage_post src vf)
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9 y10 (Z_to_bv 64 S) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 k) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0xf4))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros V PB MI ST FR DC SRC LEN HKc SEPc SB MU WM. unfold stageW, STAGE_DEPTH in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    (* split dst at k *)
    pose proof (rw_cells_split_CB psegs mc D [] (Z.to_nat cap) junkc [] [Z.to_nat k; (Z.to_nat cap - Z.to_nat k)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
    cbn [mk_CB_cells app] in DC2. clear DC.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
    replace (D + Z.of_nat (Z.to_nat k + 0)) with (D + k) in DChi by lia.
    zstep. zstep. zstep. vat_open V.
    call (memcpy_specZ (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0x100))) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) y9 y13 y14 y15 y16 y17 y18 (Z_to_bv 64 k)
            x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 F fc D S k mc src).
    all: lazymatch goal with |- evt _ _ _ => idtac | _ => first [exact SRC | exact LEN | exact DClo | exact SB | exact MI | lia] end.
    rename MI0 into MI. rename PC into DCn. clear POST.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (DCf : rw_cells psegs mx D [CB (length src) src; CB (Z.to_nat cap - length src) (firstn (Z.to_nat cap - Z.to_nat k) (skipn (Z.to_nat k) junkc))]) end.
    { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [replace (length src) with (Z.to_nat k) by lia; exact DCn|].
      cbn [cells_size csize Nat.add]. replace (D + Z.of_nat (length src + 0)) with (D + k) by lia.
      replace (Z.to_nat cap - length src)%nat with (Z.to_nat cap - Z.to_nat k)%nat by lia. exact DChi. }
    replace (Z_to_bv 64 k) with (Z_to_bv 64 (Z.of_nat (length src))) by (f_equal; lia).
    eapply stage_epilogue; eassumption.
  Qed.

  (** *** the filler path         from any record [vc] over the same program: two operand bytes, [mod (cap + 1)], dsl_fill *)
  Lemma stage_fill_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch stageW m mc -> wmono psegs m mc ->
    evt psegs (stage_post (fst (fill_src vc payload cap)) (snd (fill_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0x88))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold stageW, STAGE_DEPTH in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len vc WF) as HL. pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe.
    pose proof (wf_rng vc WF) as Rr. unfold zu64 in Rpc, Rfe, Rr.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    (* a0 = V ; jal u8 #1 *)
    zstep. zstep.
    call (dsl_u8_spec vA vc payload); [exact V| rewrite EPG; exact PB| exact MI| exact PREc|].
    clear V. rewrite EPG in *. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
    destruct (obyte (mv_frame_end vc) payload (mv_pc vc)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
    pose proof (obyte_range (mv_frame_end vc) payload (mv_pc vc) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
    rename PC into V. clear POST. rename MI0 into MI.
    pose proof (u8_pre_next vA vc payload PREc) as PRE1. rewrite (u8_pc_obyte vc payload), H1 in PRE1. cbn [fst snd] in PRE1.
    (* s3 = a ; a0 = V ; jal u8 #2 *)
    zstep. zstep. zstep.
    match type of V with VAT psegs _ _ ?vv => set (v1 := vv) in V end.
    call (dsl_u8_spec vA v1 payload); [exact V| subst v1; cbn; rewrite EPG; exact PB| exact MI| exact PRE1|].
    clear V. subst v1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn. vmcbn_in PC. vmcbn_in POST.
    destruct (obyte (mv_frame_end vc) payload pc1) as [b pc2] eqn:H2. cbn [fst snd] in PC |- *.
    pose proof (obyte_range (mv_frame_end vc) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
    rename PC into V. clear POST. rename MI0 into MI.
    pose proof (u8_pre_next _ _ _ PRE1) as PRE2. rewrite (u8_pc_obyte (set_pc vc pc1) payload) in PRE2. vmcbn_in PRE2.
    rewrite H2 in PRE2. cbn [fst snd] in PRE2.
    (* u16 ; cap + 1 ; zero-extend ; remu *)
    zstep. zstep. rewrite (shl_mod64_small b 8) by lia. rewrite (lor_pow2 8 a b) by lia.
    zstep. zstep. zstep. zstep. rewrite (Z.mod_small (a + b * 256) 4294967296) by lia. rewrite remu_lit by lia.
    pose proof (Z.mod_pos_bound (a + b * 256) (cap + 1) ltac:(lia)) as NB.
    remember ((a + b * 256) mod (cap + 1)) as n eqn:En.
    assert (U16V : u16_val vc payload = a + 256 * b).
    { unfold u16_val, u16_fun. rewrite H1, H2. reflexivity. }
    assert (U16P : u16_pc vc payload = pc2).
    { unfold u16_pc, u16_fun. rewrite H1, H2. reflexivity. }
    (* beq n, 0 *)
    zstep.
    destruct (Z.eq_dec n 0) as [N0|NP].
    - (* nothing to stage *)
      br_t K0. clear K0.
      assert (FS : fill_src vc payload cap = ([], set_pc vc pc2)).
      { unfold fill_src. rewrite U16V, U16P. replace (a + 256 * b) with (a + b * 256) by lia. rewrite <- En, N0. reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))) by (rewrite N0; reflexivity).
      eapply stage_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - (* a0 = V ; a1 = dst ; a2 = n ; jal dsl_fill ; j epilogue *)
      br_f K0. clear K0.
      set (staged := map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc))).
      assert (LS : length staged = Z.to_nat n) by (subst staged; rewrite length_map, fb_list_length; reflexivity).
      assert (FS : fill_src vc payload cap = (staged, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng (set_pc vc pc2) (fb_last (Z.to_nat n) (mv_rng vc)))).
      { unfold fill_src. rewrite U16V, U16P. replace (a + 256 * b) with (a + b * 256) by lia. rewrite <- En.
        replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NP). reflexivity. }
      rewrite FS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [Z.to_nat n; (Z.to_nat cap - Z.to_nat n)%nat] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app] in DC2. clear DC.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DC2) as [DClo DChi]. cbn [cells_size csize Nat.add] in DChi. clear DC2.
      replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) in DChi by lia.
      zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_fill_spec vA _ D n) with (junk := firstn (Z.to_nat n) junkc);
          [exact V | exact (proj1 PRE2) | exact AL | exact VP | unfold VSIZE; lia
          | exact DClo | lia | exact DP | unfold VSIZE; lia | exact MI]. }
      unfold dsl_fill_post, fillW. lazymatch goal with |- forall ms', _ -> evt _ _ _ => idtac end.
      (*     (             , BASE P3): DClo (the cells dsl_fill just overwrote) cleared before the call: post_call would
         drop it anyway, after a failing transport lia (its log note;            ENGINE `call` SENTENCES): 5.74 -> 4.69 s u *)
      clear DClo.
      lazymatch type of MI with mem_inv psegs ?mx => post_call psegs mx end.
      clear V. rename MI0 into MI. rename PC into V. rename POST into DCn. vmcbn_in DCn. vmcbn_in V. fold staged in DCn.
      zstep.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (DCf : rw_cells psegs mx D [CB (length staged) staged; CB (Z.to_nat cap - length staged) (firstn (Z.to_nat cap - Z.to_nat n) (skipn (Z.to_nat n) junkc))]) end.
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [rewrite LS; exact DCn|].
        cbn [cells_size csize Nat.add]. rewrite LS. replace (D + Z.of_nat (Z.to_nat n + 0)) with (D + n) by lia. exact DChi. }
      replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (length staged))) by (rewrite LS; f_equal; lia).
      eapply stage_epilogue; eassumption.
  Qed.

  Lemma take_ptr_pos : forall vc, 0 < take_w vc payload cap -> take_ptr vc payload = mv_prog vc + u16_pc vc payload.
  Proof.
    intros vc H. unfold take_w, take_ptr in *. destruct (u16_pc vc payload <? mv_frame_end vc); [reflexivity| lia].
  Qed.

  (** *** the literal path         from any record [vc] over the same program: n = 0 ; dsl_take(V, cap, &n) ; memcpy if n *)
  Lemma stage_take_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch stageW m mc -> wmono psegs m mc ->
    evt psegs (stage_post (fst (take_src vc payload cap)) (snd (take_src vc payload cap)))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) y19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0xcc))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL V PB MI ST FR DC MU WM. unfold stageW, STAGE_DEPTH in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len vc WF) as HL. pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe. unfold zu64 in Rpc, Rfe.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (take_w_range vc payload cap ltac:(lia) PCFE) as WR.
    pose proof (u16_bounds (mv_frame_end vc) payload (mv_pc vc) PCFE) as [_ U16R]. fold (u16_pc vc payload) in U16R.
    (* n = 0 ; a2 = &n ; a0 = V ; a1 = cap ; jal dsl_take *)
    vat_open V. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegs mx vA vc) by (vat_close; exact V); clear V;
      lazymatch goal with FR0 : rw_cells psegs mx (sp + -48) (C8 ?w0 :: ?saves) |- _ =>
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR0) as [OC FRS]; cbn [cells_size csize Nat.add] in FRS; clear FR0 end end.
    assert (SP8' : (sp + -48) mod 8 = 0) by (replace (sp + -48) with (sp - 48) by lia; rewrite Zminus_mod, SP8; reflexivity).
    call (dsl_take_spec (sp + -48) vA (sp + -48) vc payload cap lo);
      [exact V1 | rewrite EPG; exact PB | exact MI | exact PREc | lia | exact OC | exact SP8' | unfold VSIZE; lia | lia
      | rewrite EPG, EPL; lia | exact ST | lia | lia | rewrite EPG, EPL; lia |].
    clear V1. rename MI0 into MI. rename PC into V. try clear PB. rename PC0 into PB. rename PC1 into ST. rename POST into OC'.
    rewrite EPG in PB.
    pose proof WR as (W0 & W1 & W2). set (w := take_w vc payload cap) in *.
    (* ld n ; beq n, 0 *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (FR' : rw_cells psegs mx (sp + -48) ([] ++ CB (cells_size [C8 (Z_to_bv 64 w)]) (cells_bytes [C8 (Z_to_bv 64 w)]) :: [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])) end.
    { apply rw_cells_merge. cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact OC'|]. cbn [cells_size csize Nat.add]. exact FRS. }
    cbn [cells_size csize cells_bytes cbytes Nat.add] in FR'. rewrite app_nil_r in FR'. cbn [app] in FR'. clear OC' FRS.
    destruct (Z.eq_dec w 0) as [W00|WP].
    - br_t K0. clear K0.
      assert (TS : take_src vc payload cap = ([], take_vmc vc payload cap)).
      { unfold take_src. fold w. rewrite W00. reflexivity. }
      rewrite TS. cbn [fst snd].
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2. clear DC.
      replace (Z_to_bv 64 w) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))) by (rewrite W00; reflexivity).
      eapply stage_epilogue; try eassumption. cbn [length]. rewrite Nat.sub_0_r. exact DC2.
    - br_f K0. clear K0. zstep. zstep.
      rewrite (take_ptr_pos vc) by lia. rewrite EPG.
      set (src := firstn (Z.to_nat w) (skipn (Z.to_nat (u16_pc vc payload)) payload)).
      assert (TS : take_src vc payload cap = (src, take_vmc vc payload cap)) by reflexivity.
      rewrite TS. cbn [fst snd].
      pose proof (bytes_at_skipn _ _ _ (Z.to_nat (u16_pc vc payload)) PB) as S1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc vc payload)) (length payload))) with (u16_pc vc payload) in S1 by lia.
      pose proof (bytes_at_firstn _ _ _ (Z.to_nat w) S1) as SRC. fold src in SRC.
      assert (LEN : Z.of_nat (length src) = w) by (subst src; rewrite length_firstn, length_skipn; lia).
      eapply (stage_copy src junkc w (mv_prog v + u16_pc vc payload) (take_vmc vc payload cap)); try eassumption; try lia.
  Qed.

  (** *** the handle path         from record [vc]: hn = 0 ; h = dsl_hget(V, kind, &hn) ; null -> the filler path ;
      hn = min hn cap ; memcpy if hn *)
  Lemma stage_hget_path : forall (vc : vmc) (mc : word -> option BvBase.byte) (junkc c0 : list BvBase.byte)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    u8_pre vA vc payload -> mv_prog vc = mv_prog v -> mv_prog_len vc = mv_prog_len v ->
    (forall k p n, hget_res vc payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    VAT psegs mc vA vc -> u8ro psegs mc (mv_prog v) payload -> mem_inv psegs mc -> stk psegs mc lo (sp + -48) ->
    rw_cells psegs mc (sp + -48) [CB 8 c0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs mc D [CB (Z.to_nat cap) junkc] ->
    munch stageW m mc -> wmono psegs m mc ->
    let v2 := set_pc vc (u8_pc vc) in
    let res := match hget_res vc payload kind with
               | Some (_, p, n) => if p =? 0 then fill_src v2 payload cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
               | None => fill_src v2 payload cap
               end in
    evt psegs (stage_post (fst res) (snd res))
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 D) (Z_to_bv 64 cap) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 vA) (Z_to_bv 64 kind) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0x58))) fc None mc (seg_rom psegs)).
  Proof.
    intros until y31. intros PREc EPG EPL HSc V PB MI ST FR DC MU WM. cbv zeta. unfold stageW, STAGE_DEPTH in *.
    pose proof PREc as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len vc WF) as HL. pose proof (wf_pc vc WF) as Rpc. pose proof (wf_frame_end vc WF) as Rfe. unfold zu64 in Rpc, Rfe.
    rewrite EPG, EPL in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    (* hn = 0 ; a2 = &hn ; a0 = V ; a1 = kind ; jal dsl_hget *)
    vat_open V. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegs mx vA vc) by (vat_close; exact V); clear V;
      lazymatch goal with FR0 : rw_cells psegs mx (sp + -48) (C8 ?w0 :: ?saves) |- _ =>
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR0) as [OC FRS]; cbn [cells_size csize Nat.add] in FRS; clear FR0 end end.
    assert (SP8' : (sp + -48) mod 8 = 0) by (replace (sp + -48) with (sp - 48) by lia; rewrite Zminus_mod, SP8; reflexivity).
    call (dsl_hget_spec (sp + -48) vA (sp + -48) (Z_to_bv 64 0) vc payload kind lo);
      [exact V1 | rewrite EPG; exact PB | exact MI | exact PREc | exact HK | exact OC | exact SP8' | unfold VSIZE; lia | lia
      | rewrite EPG, EPL; lia | exact ST | lia | lia | rewrite EPG, EPL; lia |].
    clear V1. rename MI0 into MI. rename PC into V. try clear PB. rename PC0 into PB. rename PC1 into ST. rename POST into OC'.
    rewrite EPG in PB.
    pose proof (u8_pre_next _ _ _ PREc) as PRE2.
    (* the frame with the out cell merged back, for the continuations *)
    assert (MERGE : forall (mx : word -> option BvBase.byte) (w0 : word),
              rw_cells psegs mx (sp + -48) [C8 w0] -> rw_cells psegs mx (sp + -48 + 8) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
              rw_cells psegs mx (sp + -48) [CB 8 (le8 w0); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { intros mx w0 A B.
      pose proof (rw_cells_merge psegs mx (sp + -48) [] [C8 w0] [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]) as M.
      cbn [cells_size csize cells_bytes cbytes Nat.add] in M. rewrite app_nil_r in M. cbn [app] in M. apply M.
      apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact A|]. cbn [cells_size csize Nat.add]. exact B. }
    (* the empty-result exit through the epilogue *)
    assert (EMPTY : forall (mx : word -> option BvBase.byte) (vf : vmc) (w0 yy1 yy5 yy6 yy7 yy8 yy9 yy10 yy11 yy12 yy13 yy14 yy15 yy16 yy17 yy18 yy28 yy29 yy30 yy31 : word),
              VAT psegs mx vA vf -> u8ro psegs mx (mv_prog v) payload -> mem_inv psegs mx -> stk psegs mx lo (sp + -48) ->
              rw_cells psegs mx (sp + -48) [C8 w0] -> rw_cells psegs mx (sp + -48 + 8) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
              rw_cells psegs mx D [CB (Z.to_nat cap) junkc] -> munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 96, sp)] m mx ->
              wmono psegs m mx ->
              evt psegs (stage_post [] vf)
                (MS (mkR yy1 (Z_to_bv 64 (sp + -48)) x3 x4 yy5 yy6 yy7 yy8 yy9 yy10 yy11 yy12 yy13 yy14 yy15 yy16 yy17
                         yy18 (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 yy28 yy29 yy30 yy31)
                    F (Z_to_bv 64 (addr! (AddrU.f_stage_bytes + 0x100))) fc None mx (seg_rom psegs))).
    { intros until yy31. intros V' PB' MI' ST' A B DC' MU' WM'.
      pose proof (rw_cells_split_CB psegs _ D [] (Z.to_nat cap) junkc [] [0%nat; Z.to_nat cap] DC' ltac:(cbn [sum_nat]; lia)) as DC2.
      cbn [mk_CB_cells app firstn skipn] in DC2.
      change (Z_to_bv 64 0) with (Z_to_bv 64 (Z.of_nat (@length BvBase.byte []))).
      eapply stage_epilogue; try eassumption; [apply MERGE; [exact A| exact B]|]. cbn [length]. rewrite Nat.sub_0_r. exact DC2. }
    destruct (hget_res vc payload kind) as [[[k p] n]|] eqn:HR; cbn [hget_p hget_n] in *.
    + pose proof (dsl_hget_wf vc payload kind (k, p, n) WF HR) as (Wk & Wp & Wn). unfold zu64, zi31 in Wk, Wp, Wn.
      destruct (Z.eq_dec p 0) as [P0|PNZ].
      * (* a null entry: the filler path *)
        rewrite P0. zstep. br_t K0. clear K0. rewrite Z.eqb_refl.
        eapply (stage_fill_path (set_pc vc (u8_pc vc))); try eassumption. apply MERGE; [exact OC'| exact FRS].
      * zstep. br_f K0. clear K0. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PNZ).
        destruct (HSc k p n eq_refl PNZ) as (HB & HLn & HD1 & HV1 & HS1).
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
          (*     (             , BASE P3): the four disjointness conjuncts need only HLn HD1 HV1 HS1 LO (2.22 s u over the
             whole context); the plain lia stays as the fallback *)
          assert (HB' : bytes_at psegs mx p hsrc)
            by (eapply bytes_at_transport; [exact HB | exact MU | cbn [disjoint_from]; first [ solve [clear - HLn HD1 HV1 HS1 LO; lia] | lia ]]) end.
        clear HB.
        (* a1 = p ; ld hn ; bgeu cap, hn *)
        zstep. zstep. zstep.
        destruct (Z.le_gt_cases n cap) as [LE|GT].
        -- br_t K1. clear K1. rewrite Z.min_l by lia.
           (* beq hn, 0 *)
           zstep. destruct (Z.eq_dec n 0) as [N0|NNZ].
           ++ br_t K2. clear K2. rewrite N0. cbn [Z.to_nat firstn].
              eapply EMPTY; eassumption.
           ++ br_f K2. clear K2.
              eapply (stage_copy (firstn (Z.to_nat n) hsrc) junkc n p); try eassumption;
                first [apply MERGE; [exact OC'| exact FRS] | apply bytes_at_firstn; exact HB' | rewrite length_firstn; lia | lia].
        -- br_f K1. clear K1. rewrite Z.min_r by lia.
           (* hn = cap ; s3 = cap ; j copy *)
           vat_open V. zstep. zstep. zstep.
           lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V2 : VAT psegs mx vA (set_pc vc (u8_pc vc))) by (vat_close; exact V); clear V end.
           eapply (stage_copy (firstn (Z.to_nat cap) hsrc) junkc cap p); try eassumption;
             first [apply MERGE; [eassumption| exact FRS] | apply bytes_at_firstn; exact HB' | rewrite length_firstn; lia | lia].
    + (* a miss: the filler path *)
      zstep. br_t K0. clear K0.
      eapply (stage_fill_path (set_pc vc (u8_pc vc))); try eassumption. apply MERGE; [exact OC'| exact FRS].
  Qed.

  (** *** stage_bytes(V, dst, cap, kind) at U_STAGE_BYTES: a0 = vA, a1 = dst, a2 = cap, a3 = kind *)
  Lemma dsl_stage_spec_ : forall (x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    rw_cells psegs m D [CB (Z.to_nat cap) junk] ->
    (* the handle            the scan (after the choice byte) hits a non-null entry, [hsrc] is what it points at,
       clear of dst, V and the stack *)
    (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
       /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
    evt psegs (stage_post (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_STAGE_BYTES) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI ST DC HS. unfold stageW, STAGE_DEPTH, U_STAGE_BYTES in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rfe.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ DC) as DB. cbn [cells_size csize Nat.add] in DB.
    pose proof (munch_refl [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 96, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    (* prologue ; s3 = kind ; s1 = cap ; s0 = dst ; s2 = V ; jal u8 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
    pose proof HS as HS1.
    unfold stage_res. rewrite (u8_val_obyte v payload), (u8_pc_obyte v payload).
    destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC, HS1 |- *.
    pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
    rename PC into V. clear POST. rename MI0 into MI.
    pose proof (u8_pre_next vA v payload PRE) as PRE1. rewrite (u8_pc_obyte v payload), H1 in PRE1. cbn [fst snd] in PRE1.
    (* pick = a mod 3 ; a1 = 1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite pick3_eq by lia. zstep.
    pose proof (Z.mod_pos_bound a 3 ltac:(lia)) as M3.
    assert (EPG : mv_prog (set_pc v pc1) = mv_prog v) by reflexivity.
    assert (EPL : mv_prog_len (set_pc v pc1) = mv_prog_len v) by reflexivity.
    (* beq pick, 1 -> literal ; bne pick, 0 -> filler ; else handle *)
    zstep.
    destruct (Z.eq_dec (a mod 3) 1) as [PK1|NK1].
    - br_t K0. clear K0. rewrite PK1. cbn [Z.eqb Pos.eqb].
      eapply (stage_take_path (set_pc v pc1)); eassumption.
    - br_f K0. clear K0. zstep.
      destruct (Z.eq_dec (a mod 3) 0) as [PK0|NK0].
      + br_f K1. clear K1. rewrite PK0. cbn [Z.eqb Pos.eqb].
        eapply (stage_hget_path (set_pc v pc1)); try eassumption.
      + br_t K1. clear K1. replace (a mod 3) with 2 by lia. cbn [Z.eqb Pos.eqb].
        eapply (stage_fill_path (set_pc v pc1)); eassumption.
  Qed.
End Proof.

(** ** the closed contract *)
Lemma dsl_stage_spec : forall (sp vA D : Z) (v : vmc) (payload : list BvBase.byte) (cap kind lo : Z) (junk hsrc : list BvBase.byte)
    (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegs m D [CB (Z.to_nat cap) junk] -> 0 < D ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegs m lo sp -> lo + STAGE_DEPTH <= sp -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (stage_post x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_STAGE_BYTES) fc None m (seg_rom psegs)).
Proof. intros. eapply dsl_stage_spec_; eassumption. Qed.

(** the record stays a [u8_pre] record over the same program (well formed, cursor inside the frame), and the count is at most cap *)
Lemma fill_src_pre_next : forall vA vc payload cap, u8_pre vA vc payload -> u8_pre vA (snd (fill_src vc payload cap)) payload.
Proof.
  intros vA vc payload cap PRE. unfold fill_src.
  destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd]; [apply u16_pre_next; exact PRE|].
  pose proof (u16_pre_next vA vc payload PRE) as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  split; [apply set_rng_wf; [exact WF| apply fb_last_range; exact (wf_rng _ WF)]|]. vmcbn. vmcbn_in PL. vmcbn_in LE. vmcbn_in FE. vmcbn_in PP. vmcbn_in SEP.
  repeat split; assumption.
Qed.

Lemma stage_pre_next : forall vA v payload cap kind hsrc, u8_pre vA v payload -> 0 <= cap ->
  u8_pre vA (snd (stage_res v payload cap kind hsrc)) payload.
Proof.
  intros vA v payload cap kind hsrc PRE Hc. pose proof (u8_pre_next vA v payload PRE) as PRE1. unfold stage_res.
  destruct (u8_val v payload mod 3 =? 1); [cbn [take_src fst snd]; apply take_pre_next; [exact Hc| exact PRE1]|].
  destruct (u8_val v payload mod 3 =? 2); [apply fill_src_pre_next; exact PRE1|].
  pose proof (u8_pre_next vA _ payload PRE1) as PRE2.
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply fill_src_pre_next; exact PRE2].
  destruct (p =? 0); [apply fill_src_pre_next; exact PRE2| cbn [fst snd]; exact PRE2].
Qed.

Lemma stage_same_prog : forall v payload cap kind hsrc,
  mv_prog (snd (stage_res v payload cap kind hsrc)) = mv_prog v /\ mv_prog_len (snd (stage_res v payload cap kind hsrc)) = mv_prog_len v
  /\ mv_frame_end (snd (stage_res v payload cap kind hsrc)) = mv_frame_end v /\ mv_h (snd (stage_res v payload cap kind hsrc)) = mv_h v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; repeat split; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; repeat split; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; repeat split; reflexivity| cbn; repeat split; reflexivity].
  - destruct (_ =? 0); cbn; repeat split; reflexivity.
Qed.

Lemma stage_len : forall v payload cap kind hsrc, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  Z.of_nat (length (fst (stage_res v payload cap kind hsrc))) <= cap.
Proof.
  intros v payload cap kind hsrc Hc LE. unfold stage_res, take_src, fill_src.
  assert (FL : forall vc, Z.of_nat (length (fst (let n := u16_val vc payload mod (cap + 1) in let vc' := set_pc vc (u16_pc vc payload) in
            if n =? 0 then ([], vc') else (map (Z_to_bv 8) (fb_list (Z.to_nat n) (mv_rng vc')), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng vc' (fb_last (Z.to_nat n) (mv_rng vc')))))) <= cap).
  { intros vc. cbv zeta. pose proof (Z.mod_pos_bound (u16_val vc payload) (cap + 1) ltac:(lia)) as B.
    destruct (u16_val vc payload mod (cap + 1) =? 0); cbn [fst snd length]; [lia|]. rewrite length_map, fb_list_length. lia. }
  destruct (u8_val v payload mod 3 =? 1).
  { cbn [fst snd]. rewrite length_firstn. pose proof (take_w_range (set_pc v (u8_pc v)) payload cap Hc ltac:(cbn; pose proof (u8_pc_mono v LE); lia)) as (A & B & C). lia. }
  destruct (u8_val v payload mod 3 =? 2); [apply FL|].
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|]; [| apply FL].
  destruct (p =? 0); [apply FL|]. cbn [fst snd]. rewrite length_firstn. lia.
Qed.

(** the CONSUMER form (ctx41): the post with its footprint and fields spelled out (what Lib/Tac's [call] transports against) *)
Definition stage_postW (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
    (sp vA D : Z) (v : vmc) (payload : list BvBase.byte) (cap lo : Z) (m : word -> option BvBase.byte)
    (staged : list BvBase.byte) (vf : vmc) : machine_state -> Prop :=
  fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (junk' : list BvBase.byte) (m' : word -> option BvBase.byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (Z.of_nat (length staged))) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - 96, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA vf /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' D [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'].

Lemma dsl_stage_specW : forall (sp vA D : Z) (v : vmc) (payload : list BvBase.byte) (cap kind lo : Z) (junk hsrc : list BvBase.byte)
    (m : word -> option BvBase.byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= kind < 2^31 -> 1 <= cap <= 65535 ->
  rw_cells psegs m D [CB (Z.to_nat cap) junk] -> 0 < D ->
  (D + cap <= vA \/ vA + VSIZE <= D) -> (D + cap <= lo \/ sp <= D) -> (D + cap <= mv_prog v \/ mv_prog v + mv_prog_len v <= D) ->
  (forall k p n, hget_res (set_pc v (u8_pc v)) payload kind = Some (k, p, n) -> p <> 0 ->
     bytes_at psegs m p hsrc /\ Z.of_nat (length hsrc) = n
     /\ (p + n <= D \/ D + cap <= p) /\ (p + n <= vA \/ vA + VSIZE <= p) /\ (p + n <= lo \/ sp <= p)) ->
  stk psegs m lo sp -> lo + STAGE_DEPTH <= sp -> sp mod 8 = 0 ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (stage_postW x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA D v payload cap lo m
               (fst (stage_res v payload cap kind hsrc)) (snd (stage_res v payload cap kind hsrc)))
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 D) (Z_to_bv 64 cap) (Z_to_bv 64 kind) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_STAGE_BYTES) fc None m (seg_rom psegs)).
Proof.
  intros. eapply evt_mono; [eapply dsl_stage_spec; eassumption|].
  intros ms' PO. unfold stage_post, stageW in PO. exact PO.
Qed.
