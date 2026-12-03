(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A_hgetA.v (md5                                 ); names kept (   (c)); module paths by                  
   dsl_hget is byte-equal 11-15 / r2 (           , api-driver.asan); entry through the r2 AddrA.
   Hand change: the 11-15 numeral of A_HGET_LOOP in three `change`s -> addr! (AddrA.f_dsl_hget + 0x94). *)
(* reloc14 3d0368f2b091affd0b9267bb3ae6b085 *)
(*           (ASan family (c),           ): dsl_hget on the set-16 dsl ASan image in the footprint form, the
   twin of             's dsl_hget_spec (its model hget_scan / hget_res / hget_p / hget_n, imported). On ASan dsl_hget
   inlines dsl_u8 (the operand byte, with the payload's partial-granule shadow check), then        the 16 handle slots
   from slot u8 mod 16, checking each slot's kind word through V's shadow; on a hit it checks the size and pointer
   words and the out slot OA through the shadow, stores the size to *OA and returns the pointer; after 16 misses it
   returns 0. A 16-byte frame (ra only); no call reachable on the good paths. Premises and post as A_take r2's
   (family (a)), with the out slot written only on a hit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_HGET : Z := AddrA.f_dsl_hget.
Definition A_HGET_LOOP : Z := (addr! (AddrA.f_dsl_hget + 0x94)).   (** the       loop's head, [a1115] *)

(* every register but a0 .. a7 kept; t0 is written only on the unreachable partial-granule path. [r] = the      's
   result (dsl_hget_postA: the whole scan's) *)
Definition dsl_hget_postR (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (lo : Z)
    (m : word -> option byte) (r : option (Z * Z * Z)) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hget_p r)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 16, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (u8_pc v)) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' OA [C8 (hget_n r old)]
    /\ shbase_ok psegs m' /\ shz0 psegs m' vA VSIZE /\ shz psegs m' (mv_prog v) (mv_prog_len v) /\ shz0 psegs m' OA 8.
Definition dsl_hget_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  dsl_hget_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc ra sp vA OA old v payload lo m
    (hget_res v payload kind).

(** the entry's shadow arithmetic, stated outside the Section: in the entry's context (the Section's separations
    plus amem_rng's two cases per object) lia ran out of stack *)
Lemma amem_rng_bnd : forall a n, amem_rng a n -> 0 <= a /\ a + n <= 2 ^ 47.
Proof. intros a n [H|H]; unfold SHB, HIGHMEM_LO in *; lia. Qed.

Lemma shz_len_divA : forall p n r, 0 <= p -> 0 < n ->
  Z.of_nat (length (shz_bytes p n r)) = (p + n - 1) / 8 - p / 8 + 1.
Proof.
  intros p n r P N. unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma nshz_lenA : forall p n r, 0 <= p -> 0 < n -> Z.of_nat (nshz p n) = Z.of_nat (length (shz_bytes p n r)).
Proof.
  intros p n r P N. rewrite shz_len_divA by assumption. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia.
Qed.

Lemma nshz_alA : forall p k, 0 <= p -> p mod 8 = 0 -> 0 < k -> nshz p (8 * k) = Z.to_nat k.
Proof.
  intros p k P A K. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

(* an object's shadow lies in [SHB, HIGHMEM_LO) *)
Lemma shadow_topA : forall a n, amem_rng a n -> 0 < n ->
  SHB <= shadow_of a /\ shadow_of a + Z.of_nat (nshz a n) <= HIGHMEM_LO.
Proof.
  intros a n Ha N. pose proof (amem_rng_bnd a n Ha) as B. unfold amem_rng, nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. change (2 ^ 47) with 140737488355328 in *.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  destruct Ha as [Ha|Ha]; Z.div_mod_to_equations; lia.
Qed.

(* so every shadow lies on one side of an object: below it in HighMem, above it in LowMem *)
Lemma shadow_side3A : forall c k s1 e1 s2 e2 s3 e3, amem_rng c k ->
  SHB <= s1 -> e1 <= HIGHMEM_LO -> SHB <= s2 -> e2 <= HIGHMEM_LO -> SHB <= s3 -> e3 <= HIGHMEM_LO ->
  (e1 <= c /\ e2 <= c /\ e3 <= c) \/ (c + k <= s1 /\ c + k <= s2 /\ c + k <= s3).
Proof. intros c k s1 e1 s2 e2 s3 e3 [(? & ?)|(? & ?)] **; [right|left]; unfold SHB, HIGHMEM_LO in *; lia. Qed.

Lemma shadow_side2A : forall c k s1 e1 s2 e2, amem_rng c k ->
  SHB <= s1 -> e1 <= HIGHMEM_LO -> SHB <= s2 -> e2 <= HIGHMEM_LO ->
  (e1 <= c /\ e2 <= c) \/ (c + k <= s1 /\ c + k <= s2).
Proof. intros c k s1 e1 s2 e2 [(? & ?)|(? & ?)] **; [right|left]; unfold SHB, HIGHMEM_LO in *; lia. Qed.

Section HgetA.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z)
            (m : word -> option byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis OAL : OA mod 8 = 0.
  Hypothesis OSV : OA + 8 <= vA \/ vA + VSIZE <= OA.
  Hypothesis OSS : OA + 8 <= sp - 16 \/ sp <= OA.
  Hypothesis OSP : OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA.
  Hypothesis LO : lo + 16 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SEPV : sp <= vA \/ vA + VSIZE <= sp - 16.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis PLP : 0 < mv_prog_len v.
  Hypothesis SHB0 : shbase_ok psegs m.
  Hypothesis SZV0 : shz0 psegs m vA VSIZE.
  Hypothesis SZP0 : shz psegs m (mv_prog v) (mv_prog_len v).
  Hypothesis SZO0 : shz0 psegs m OA 8.
  Hypothesis RV : amem_rng vA VSIZE.
  Hypothesis RP : amem_rng (mv_prog v) (mv_prog_len v).
  Hypothesis RO : amem_rng OA 8.
  Hypothesis VIM : AddrA.img_hi <= vA.
  Hypothesis OIM : AddrA.img_hi <= OA.

  Let POST := dsl_hget_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v payload kind lo m.

  (* the shadow band lies outside the action's write set *)
  Lemma band_out : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (OA, OA + 8); (sp - 16, sp)] x.
  Proof.
    intros x Hx. pose proof (@ATOP_lo rc) as ALO. cbn [outside].
    unfold amem_rng, SHB, HIGHMEM_LO in *. unfold VSIZE in *. repeat split; try exact I; lia.
  Qed.

  (** the post's last four conjuncts and the payload, from the start's facts and the action's munch *)
  Lemma hget_post_facts : forall m', munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 16, sp)] m m' -> wmono psegs m m' ->
    u8ro psegs m (mv_prog v) payload ->
    u8ro psegs m' (mv_prog v) payload /\ shbase_ok psegs m' /\ shz0 psegs m' vA VSIZE
    /\ shz psegs m' (mv_prog v) (mv_prog_len v) /\ shz0 psegs m' OA 8.
  Proof.
    intros m' MU WM PB. pose proof (@ATOP_lo rc) as ALO.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV |- *.
    unfold amem_rng, SHB, HIGHMEM_LO in RV, RP, RO. unfold VSIZE in *.
    split; [| split; [| split; [| split]]].
    - unfold u8ro in *. eapply bytes_at_munch; [exact PB| exact MU|]. intros i Hi. cbn [outside]. repeat split; try exact I; lia.
    - unfold shbase_ok, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR.
      split.
      + eapply rw_cells_munch; [exact GOT| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      + eapply rw_cells_munch; [exact SHV| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
    - eapply shz0_munch; [lia| lia| lia| exact band_out| exact SZV0| exact MU].
    - eapply shz_munch; [lia| lia| lia| exact band_out| exact SZP0| exact MU].
    - eapply shz0_munch; [lia| lia| lia| exact band_out| exact SZO0| exact MU].
  Qed.

  Let POSTR := dsl_hget_postR x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v
                 payload lo m.

  (*           (    speed): a hypothesis wrapped in [id] is invisible to lia (the stepper's side conditions), so a
     disjunctive premise no step needs does not double every lia call; [unfold id in H] gives it back *)
  Local Ltac hideH H := let T := type of H in change T with (id T) in H.

  (** the       loop's head [a1115]: index t, c        left; memory m1 = after the operand byte (and the pc store) *)
  Lemma hget_loopA : forall (c : nat) (t SV SO : Z) (y10 y17 : word) (m1 : word -> option byte) (junk : list byte),
    (0 < c <= 16)%nat -> (0 <= t /\ t + Z.of_nat c <= 300) ->
    id (SV = Z.shiftr vA 3 + SHB) -> id (SO = Z.shiftr OA 3 + SHB) ->
    0 <= SV -> SV + 81 <= lo -> (SV + 81 <= vA \/ vA + 648 <= SV) -> (SV + 81 <= OA \/ OA + 8 <= SV) ->
    0 <= SO -> SO + 1 <= lo -> (SO + 1 <= OA \/ OA + 8 <= SO) ->
    let v1 := set_pc v (u8_pc v) in
    rw_cells psegs m1 vA (vcells_lo v1) -> rw_cells psegs m1 (vA + 192) (hcells (mv_h v)) ->
    rw_cells psegs m1 (vA + 576) (vcells_hi v1) ->
    mem_inv psegs m1 -> stk psegs m1 lo (sp + -16) ->
    rw_cells psegs m1 (sp + -16) [CB 8 (firstn 8 junk); C8 x1] -> rw_cells psegs m1 OA [C8 old] ->
    u8ro psegs m1 SV (repeat (Z_to_bv 8 0) 81) -> u8ro psegs m1 SO (repeat (Z_to_bv 8 0) 1) ->
    munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 16, sp)] m m1 -> wmono psegs m m1 ->
    u8ro psegs m (mv_prog v) payload ->
    rng RNG lo (sp - lo) -> rng RNG vA 648 -> rng RNG SV 81 -> rng RNG OA 8 -> rng RNG SO 1 ->
    (forall r, hget_scan (mv_h v) t c kind = r ->
      evtF psegs RNG (POSTR r)
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 x5 x6 x7 x8 x9 y10 (Z_to_bv 64 kind) (Z_to_bv 64 OA) (Z_to_bv 64 t)
                 (Z_to_bv 64 (vA + 192)) (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.of_nat c)) y17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 A_HGET_LOOP) fc None m1 (seg_rom psegs))).
  Proof.
    induction c as [|c IH];
      intros t SV SO y10 y17 m1 junk Hc Ht ESV ESO SV0 SVS SVV SVO SO0 SOS SOO v1 VLO VH VHI MI ST FR OC SZV SZO MU WM PB0
             FSTK FV FVS FO FOS r Hr; [lia|].
    hideH SVV. hideH SVO. hideH SOO.   (*           (    speed): only the store *OA := n needs them *)
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64 + 16) by (destruct ST as (? & ? & _); lia).
    pose proof (Z.mod_pos_bound t 16 ltac:(lia)) as TM.
    pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    unfold amem_rng, SHB, HIGHMEM_LO in RV, RO.
    (* the store tactic's disjointness check needs the shadow fact's length as a literal *)
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    (* slot = t mod 16 out of the array *)
    destruct (nth_error (mv_h v) (Z.to_nat (t mod 16))) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h v) (Z.to_nat (t mod 16)) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof (wf_h v WF) as WH. rewrite SPLIT in WH. apply Forall_app in WH. destruct WH as [_ WH].
    inversion WH as [|e' l We Wpost]; subst e' l.
    destruct e as [[kj pj] nj]. cbn in We. destruct We as (Wk & Wp & Wn). unfold zi31, zu64 in Wk, Wp, Wn.
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (VPRE & VE & VPOST).
    rewrite LPRE, Z2Nat.id in VE by lia.
    unfold hcell in VE. remember (vA + 192 + 24 * (t mod 16)) as hA eqn:EhA. clear VPRE VPOST.
    (*           (    speed): the slot's own footprint fact, so the stepper's access search finds it first (its
       fallback tries every rng fact with lia) *)
    assert (FHA : rng RNG hA 24) by (apply (rng_sub' RNG vA 648 hA 24 FV); subst hA; lia).
    cbn [hget_scan] in Hr. rewrite NE in Hr.
    unfold A_HGET_LOOP.
    (* andi a0,a3,15 ; slli ; slli ; sub ; add *)
    zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16.
    (*           (    speed): from here on the slot index t mod 16 is an opaque [tm] with its bounds TM, so the
       stepper's lia sees no mod; SPLIT / LPRE (spent) are cleared *)
    clear SPLIT LPRE. set (tm := t mod 16) in *. clearbody tm.
    (*           (    speed): register-only steps; the memory facts are hidden from the stepper (no memory changes) *)
    pose proof (conj VLO (conj VH (conj VHI (conj FR (conj OC (conj SZV (conj SZO VE))))))) as KEEPA.
    clear VLO VH VHI FR OC SZV SZO VE.
    zstep. zstep. zstep. rewrite (shl_mod64_small tm 5), (shl_mod64_small tm 3) by lia.
    replace (tm * 2^5 - tm * 2^3) with (24 * tm) by lia.
    zstep. rewrite <- EhA.
    (* srl ; add ; lb shadow(h.kind) ; bnez *)
    zstep. zstep.
    destruct KEEPA as (VLO & VH & VHI & FR & OC & SZV & SZO & VE).
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * tm)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * tm) with (vA + 8 * (24 + 3 * tm)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * tm).
    zstep. zstep. if_false.
    (* lw kind_j ; beq kind_j,kind.           (    speed): the load reads VE only; the other memory facts are hidden
       across the load and the branch (no memory changes) *)
    pose proof (conj VLO (conj VH (conj VHI (conj FR (conj OC (conj SZV SZO)))))) as KEEPL.
    clear VLO VH VHI FR OC SZV SZO.
    zstep. rewrite (sx32_small kj) by lia. zstep.
    destruct (Z.eq_dec kj kind) as [EK|NK].
    - (* hit *)
      brF_t K1. clear K1. destruct KEEPL as (VLO & VH & VHI & FR & OC & SZV & SZO).
      replace (kj =? kind) with true in Hr by (symmetry; apply Z.eqb_eq; exact EK). subst r.
      (* addi a1,a0,16 ; srl ; add ; lbu shadow(h.n) ; bnez *)
      zstep. zstep. zstep.
      assert (ESH16 : Z.shiftr (hA + 16) 3 + SHB = SV + (26 + 3 * tm)).
      { rewrite EhA. unfold id in ESV. rewrite ESV.
        replace (vA + 192 + 24 * tm + 16) with (vA + 8 * (26 + 3 * tm)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH16. shz_rd SZV (26 + 3 * tm). zstep. zstep. if_false.
      (* srl a3,a2,3 ; add ; lbu shadow(OA) ; bnez *)
      zstep. zstep. replace (Z.shiftr OA 3 + SHB) with SO by (unfold id in ESO; lia).
      shz_rd SZO 0. fix0. zstep. zstep. if_false.
      (* ld a1,0(a1) : n ; addi a0,a0,8 ; sd a1,0(a2) : *OA := n. V's chunks keep symbolic sizes: hidden from the
         store tactic and carried across by their own munch *)
      pose proof (conj VLO (conj VH VHI)) as KEEP. clear VLO VH VHI SZO.
      pose proof (conj FR SZV) as KEEPN. clear FR SZV.   (*           (    speed): hidden across the load only *)
      zstep. zstep.
      destruct KEEPN as (FR & SZV).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?ms _) =>
        pose proof (munch_refl [(OA, OA + 8)] ms) as MU1; pose proof (wmono_refl psegs ms) as WM1 end.
      unfold id in SVV, SVO, SOO.   (* the store needs the separations *)
      zstep.
      destruct KEEP as (VLO & VH & VHI).
      lazymatch goal with M : munch [(OA, OA + 8)] ?m1' ?mf |- _ =>
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VLO;
          [| exact M| intros x Hx; rewrite vcells_lo_size in Hx; cbn [outside]; split; [lia| exact I]];
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VH;
          [| exact M| intros x Hx; rewrite hcells_size, HL in Hx; cbn [outside]; split; [lia| exact I]];
        apply (rw_cells_munch psegs [(OA, OA + 8)] m1' mf) in VHI;
          [| exact M| intros x Hx; cbn in Hx; cbn [outside]; split; [lia| exact I]] end.
      hideH SVV. hideH SVO. hideH SOO.
      (* srl a1,a0,3 ; add ; lbu shadow(h.p) ; bnez ; ld a0,0(a0) : p ; j *)
      zstep. zstep.
      assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * tm)).
      { rewrite EhA. unfold id in ESV. rewrite ESV.
        replace (vA + 192 + 24 * tm + 8) with (vA + 8 * (25 + 3 * tm)) by lia. rewrite shr3_add by lia. ring. }
      rewrite ESH8. shz_rd SZV (25 + 3 * tm). zstep. zstep. if_false.
      (* ld a0,0(a0) : p ; j.           (    speed): the load reads VE only; the rest hidden (no memory changes) *)
      pose proof (conj VLO (conj VH (conj VHI (conj OC (conj FR SZV))))) as KEEPP. clear VLO VH VHI OC FR SZV.
      zstep. zstep.
      destruct KEEPP as (VLO & VH & VHI & OC & FR & SZV).
      (* ld ra ; addi sp ; ret *)
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold POSTR, dsl_hget_postR. cbn [hget_p hget_n]. do 8 eexists.
      lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf |- _ =>
        pose proof (hget_post_facts mf M W PB0) as (PB' & SB' & SVf & SPf & SOf) end.
      split; [reflexivity|].
      split; [match goal with H : munch _ m _ |- _ => exact H end|].
      split; [match goal with H : wmono _ m _ |- _ => exact H end|].
      split; [assumption|].
      split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegs mx vA v1 HL)) end;
              split; [exact VLO| split; [exact VH| exact VHI]]|].
      split; [exact PB'|]. split; [assumption|]. split; [exact OC|].
      split; [exact SB'|]. split; [exact SVf|]. split; [exact SPf| exact SOf].
    - (* miss: the next      , or none left *)
      brF_f K1. clear K1. destruct KEEPL as (VLO & VH & VHI & FR & OC & SZV & SZO).
      replace (kj =? kind) with false in Hr by (symmetry; apply Z.eqb_neq; exact NK).
      (* addiw a6,a6,-1 ; addi a3,a3,1 ; bnez a6 *)
      zstep. replace (Z.of_nat (S c) + -1) with (Z.of_nat c) by lia. rewrite swrap32_id by lia.
      zstep. zstep.
      destruct (Nat.eq_dec c 0) as [C0|CP].
      + (* no live handle of that kind: a0 = 0 *)
        brF_f K3. clear K3. subst c. cbn [hget_scan] in Hr. subst r.
        (* j ; li a0,0 ; ld ra ; addi sp ; ret *)
        zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
        apply evtF_done. unfold POSTR, dsl_hget_postR. cbn [hget_p hget_n]. do 8 eexists.
        pose proof (hget_post_facts m1 MU WM PB0) as (PB' & SB' & SVf & SPf & SOf).
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
        split; [lazymatch goal with |- VAT _ ?mx _ _ => apply (proj2 (VAT_hsplit psegs mx vA v1 HL)) end;
                split; [exact VLO| split; [exact VH| exact VHI]]|].
        split; [exact PB'|]. split; [assumption|]. split; [exact OC|].
        split; [exact SB'|]. split; [exact SVf|]. split; [exact SPf| exact SOf].
      + brF_t K3. clear K3. unfold id in SVV, SVO, SOO.
        eapply (IH (t + 1)); try eassumption; try lia.
  Qed.

  Lemma dsl_hget_specA_ : forall (x13 x14 x15 x16 x17 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    rw_cells psegs m OA [C8 old] ->
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG OA 8 -> rng RNG (shadow_of OA) 1 ->
    evtF psegs RNG POST
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HGET) fc None m (seg_rom psegs)).
  Proof.
    intros x13 x14 x15 x16 x17 V PB MI ST OC FSTK FIMG FV FVS FP FPS FO FOS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (amem_rng_bnd _ _ RP) as [_ PB47]. pose proof (amem_rng_bnd _ _ RO) as [OA0 _].
    pose proof (u8_val_range v payload) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* V's 81 shadow bytes and OA's one, at their aligned bases; every shadow lies in [SHB, HIGHMEM_LO) *)
    pose proof (nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (nshz_alA OA 1 OA0 OAL ltac:(lia)) as N1. change (8 * 1) with 8 in N1. change (Z.to_nat 1) with 1%nat in N1.
    pose proof (shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (shadow_topA OA 8 RO ltac:(lia)) as [SO0 SOT].
    pose proof (shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. rewrite N1 in SOT. change (Z.of_nat 81) with 81 in SVT. change (Z.of_nat 1) with 1 in SOT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    pose proof SZO0 as SZO. unfold shz0 in SZO. rewrite N1 in SZO.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (HN1 : Z.of_nat (length (repeat (Z_to_bv 8 0) 1)) = 1) by (rewrite repeat_length; reflexivity).
    (* the payload's shadow, as one cell fact the walk kit carries, its base and length as atoms (as in A_flag) *)
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZO, SZU, FVS, FOS, FPS, SV0, SVT, SO0, SOT, SP0, SPT.
    (* one disjunction per object: the three shadows lie below V (V in HighMem) or above it (LowMem); the same for OA *)
    pose proof (shadow_side3A vA 648 _ _ _ _ _ _ RV SV0 SVT SO0 SOT SP0 SPT) as SVR.
    pose proof (shadow_side2A OA 8 _ _ _ _ RO SV0 SVT SO0 SOT) as SOR.
    hideH SOR.   (*           (    speed): OA's shadow sides are needed only to enter the loop (unhidden there) *)
    (* the payload as it is at entry, hidden from the walk kit (the loop's post reads it at m) *)
    assert (PB0 : id (u8ro psegs m (mv_prog v) payload)) by exact PB.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SO := Z.shiftr OA 3 + SHB) in *; assert (ESO : id (SO = Z.shiftr OA 3 + SHB)) by reflexivity; clearbody SO.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold A_DSL_HGET.
    (* add sp,-16 ; sd ra,8(sp) ; auipc ; ld GOT ; ld a5 = shadow base *)
    zstep. carve_frame 16%nat ST. zstep.
    zstep. zstep. zstep.
    clear GOT SHV.
    (* addi a3,a0,16 ; srl ; add ; lbu shadow(V+16) ; bnez *)
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    (* addi a4,a0,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    (* ld frame_end ; ld pc ; bgeu pc,frame_end *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - (* a byte is left in the frame (dsl_u8, inlined) *)
      brF_f K2. clear K2.
      (* srl a7,a0,3 ; add ; lbu shadow(V) ; bnez *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV 0. fix0. zstep. zstep. if_false.
      (* lbu shadow(V+16) again ; bnez *)
      shz_rd SZV 2. zstep. zstep. if_false.
      (* ld prog ; addi a7,pc,1 ; sd pc+1 ; add prog+pc ; srl ; add *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* lb shadow(prog+pc) ; bnez: the operand byte is addressable *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                    SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
        assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      zstep.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + (* a whole granule: shadow byte 0 *)
        subst ks. zstep. if_false.
        (* lbu a3,0(prog+pc) ; j *)
        destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
        zstep. zstep.
        (* addi a4,a0,192 ; li a6,16: the       loop's head *)
        zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (V1 : VAT psegs mx vA (set_pc v (u8_pc v)))
            by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT);
                cbv beta iota; vat_close; exact V) end.
        pose proof (proj1 (VAT_hsplit psegs _ vA (set_pc v (u8_pc v)) HL) V1) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
        pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
        assert (HR : hget_scan (mv_h v) (bv_unsigned b) 16 kind = hget_res v payload kind).
        { unfold hget_res, u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
          rewrite ZB. reflexivity. }
        unfold id in PB0. unfold POST, dsl_hget_postA.
        change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)). change (Z_to_bv 64 (addr! (AddrA.f_dsl_hget + 0x94))) with (Z_to_bv 64 A_HGET_LOOP).
        unfold id in SOR. eapply (hget_loopA 16 (bv_unsigned b) SV SO); try eassumption; try lia.
      + (* the last, partial granule: bnez taken, then (x & 7) < k *)
        assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3. clear K3.
        (* andi a6,a3,7 ; blt a6,a4 (taken) *)
        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        (* lbu a3,0(prog+pc) ; j *)
        destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
        pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
        zstep. zstep.
        (* addi a4,a0,192 ; li a6,16: the       loop's head *)
        zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (V1 : VAT psegs mx vA (set_pc v (u8_pc v)))
            by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT);
                cbv beta iota; vat_close; exact V) end.
        pose proof (proj1 (VAT_hsplit psegs _ vA (set_pc v (u8_pc v)) HL) V1) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
        pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
        assert (HR : hget_scan (mv_h v) (bv_unsigned b) 16 kind = hget_res v payload kind).
        { unfold hget_res, u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
          rewrite ZB. reflexivity. }
        unfold id in PB0. unfold POST, dsl_hget_postA.
        change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)). change (Z_to_bv 64 (addr! (AddrA.f_dsl_hget + 0x94))) with (Z_to_bv 64 A_HGET_LOOP).
        unfold id in SOR. eapply (hget_loopA 16 (bv_unsigned b) SV SO); try eassumption; try lia.
    - (* the frame is spent: the operand is 0 and pc stays *)
      brF_t K2. clear K2.
      (* li a3,0 ; addi a4,a0,192 ; li a6,16 *)
      zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx vA (set_pc v (u8_pc v)))
          by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE);
              cbv beta iota; vat_close; exact V) end.
      pose proof (proj1 (VAT_hsplit psegs _ vA (set_pc v (u8_pc v)) HL) V1) as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
      assert (HR : hget_scan (mv_h v) 0 16 kind = hget_res v payload kind).
      { unfold hget_res, u8_val. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE).
        reflexivity. }
      unfold id in PB0. unfold POST, dsl_hget_postA.
      change (Z_to_bv 64 16) with (Z_to_bv 64 (Z.of_nat 16)). change (Z_to_bv 64 (addr! (AddrA.f_dsl_hget + 0x94))) with (Z_to_bv 64 A_HGET_LOOP).
      unfold id in SOR. eapply (hget_loopA 16 0 SV SO); try eassumption; try lia.
  Qed.

End HgetA.

Section HgetTop.
  Context {rc : runConstT}.

  (** dsl_hget on ASan, from its entry: the twin of H_hget.dsl_hget_spec, with the shadow and footprint premises *)
  Lemma dsl_hget_specA : forall (RNG : footprint) (sp vA OA : Z) (old : word) (v : vmc) (payload : list byte) (kind lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
    0 <= kind < 2^31 ->
    rw_cells psegs m OA [C8 old] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 16 \/ sp <= OA) ->
    (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
    stk psegs m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    (sp <= vA \/ vA + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) -> shz0 psegs m OA 8 ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> amem_rng OA 8 ->
    AddrA.img_hi <= vA -> AddrA.img_hi <= OA ->
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG OA 8 -> rng RNG (shadow_of OA) 1 ->
    evtF psegs RNG
      (dsl_hget_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA old v
                      payload kind lo m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 OA) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HGET) fc None m (seg_rom psegs)).
  Proof. intros. eapply dsl_hget_specA_; eassumption. Qed.
End HgetTop.
