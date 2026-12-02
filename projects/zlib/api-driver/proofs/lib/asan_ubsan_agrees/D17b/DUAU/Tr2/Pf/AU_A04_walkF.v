(*                        (api r2         , ASAN+UBSAN pin                     , lps         ; row AU_A04,              ,
         walk first, the proof waits on the AU proof library): the MACHINE PIECES of ARM 4 (def_params) INLINED in the r2
   ASan+UBSan target_run, in the footprint form (LibA ExecF.evtF over a footprint RNG; DUA/Sp FpKitA's zstep / brF_t /
   brF_f), as          's                     ;                UBSan walk (                , u4_s0 .. u4_s11) with the AU
   offsets and the AU loop register file (                   item 9; ArmStmtA.arm_regsA): s1 = the slot base, s5 = F + 160,
   s7 = F's shadow, s8 = 1, s10 = V, s11 = V + 576; at the entry s4 = V + 192 and s6 = 4.
   The arm's sanitizer sites (AU_A04.v: ub 1, asan 7, shadow sb 4) are walked here: the UBSan alignment trap of s (+0xbfc,
   not taken: s 8-aligned), the ASan shadow checks of the z_stream fields the arm writes and reads (not taken: zero shadow),
   and the four use-after-scope stores to F's shadow (pending.i @F+128 / bits.i @F+144: 4 on entry, 0xf8 on exit).
   The arm leaves at the AU accounting tail's entry target_run+0x35e4 (the AU site acct_tailK_r2's tail_clamp,             ).
   r2 AU listing (                            ,              asan-ubsan), symbol + offset only:
     +0xb7c sd s6,360(s1) ; sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def                          (au4_s0)
     +0xb90 mv s2,a0 ; mv a0,s10 ; jal dsl_u8                                                                    (au4_s1)
     +0xb9c mv s6,a0 ; mv a0,s10 ; jal dsl_u8                                                                    (au4_s2)
     +0xba8 mv s8,a0 ; li a0,4 ; sb a0,16(s7) ; ld a1,208(s1) ; sw zero,0(a1) ; sb a0,18(s7) ; ld a0,200(s1) ;
            sw zero,0(a0) ; li s4,2 ; beqz s2 [-> +0xdf0] ; ld a0,424(s1) ; ld a0,1216(a0) ; beqz a0 [-> +0xdf0] ;
            ld a0,504(s1) ; or a4,a0,256 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ; jal dsl_hset                (au4_s3)
     +0xdf0 li a0,-8 ; sb a0,16(s7) ; sb a0,18(s7) ; j +0x2eb4 ; li s8,1 ; ld s6,360(s1) ; j +0x35e4             (au4_skip)
   (au4_s4 .. au4_s11 follow as they are written.) Slots (ASpFrame): s1+208 = ta_pend = F + 128, s1+200 = ta_bits = F + 144,
   s1+424 = ta_sco = A_SCO_BASE (+ 1216 = AddrAU.d_sc_out), s1+392 = ta_shoff = SHB, s1+368 = ta_dlen223 = F + 160;
   s1+360 and s1+504 are arm scratch (ASpFrame A_SCR3, A_SCR4). Names: the AddrAU names only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation MSt := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS.
Local Notation mkRr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR.
Local Notation rwc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells.
Local Notation K8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
Local Notation K4 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4.
Local Notation K1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
Local Notation retpc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc.
Local Notation segrom := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom.
Local Notation munchF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch.
Local Notation wmonoF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono.
Local Notation meminv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv.

Definition AU4_ENTRY : Z := (addr! (AddrAU.f_target_run + 0xb7c)).        (** = A_ARM_ENTRY 4 *)
Definition AU4_E1 : Z := (addr! (AddrAU.f_target_run + 0xb80)).           (** after the op word's store *)
Definition AU4_RET_WD : Z := (addr! (AddrAU.f_target_run + 0xb90)).       (** ra of [jal want_def] *)
Definition AU4_RET_U8A : Z := (addr! (AddrAU.f_target_run + 0xb9c)).      (** ra of the 1st [jal dsl_u8] (level byte) *)
Definition AU4_RET_U8B : Z := (addr! (AddrAU.f_target_run + 0xba8)).      (** ra of the 2nd [jal dsl_u8] (strategy byte) *)
Definition AU4_RET_HSET : Z := (addr! (AddrAU.f_target_run + 0xbf8)).     (** ra of [jal dsl_hset] *)
Definition AU4_RET_U8C : Z := (addr! (AddrAU.f_target_run + 0xc70)).      (** ra of the 3rd [jal dsl_u8] (u16 low byte) *)
Definition AU4_RET_U8D : Z := (addr! (AddrAU.f_target_run + 0xc7c)).      (** ra of the 4th [jal dsl_u8] (u16 high byte) *)
Definition AU4_RET_PARAMS : Z := (addr! (AddrAU.f_target_run + 0xd38)).   (** ra of [jal deflateParams] *)
Definition AU4_RET_PEND : Z := (addr! (AddrAU.f_target_run + 0xd54)).     (** ra of [jal deflatePending] *)
Definition AU4_RET_NOTE : Z := (addr! (AddrAU.f_target_run + 0xd78)).     (** ra of [jal dsl_note] *)
Definition AU4_MSG : Z := (addr! (AddrAU.f_target_run + 0xdbc)).          (** the note_msg call = ra of [jal dsl_report] *)
Definition AU4_RET_MSG : Z := (addr! (AddrAU.f_target_run + 0xdc8)).      (** ra of [jal note_msg] *)
Definition AU4_SKIP : Z := (addr! (AddrAU.f_target_run + 0xdf0)).         (** the re-poison, then the tail *)
Definition AU_TAIL_CLAMP : Z := (addr! (AddrAU.f_target_run + 0x35e4)).   (** the AU accounting tail's entry (acct_tailK_r2) *)
Definition AU4_FMT : Z := (addr! (AddrAU.p_target_run__d5c - 1528)).      (** .rodata: the note's format (auipc at +0xd5c) *)
Definition AU4_OUT : Z := (addr! (AddrAU.p_target_run__da8 - 1924)).      (** .rodata: the report's label (auipc at +0xda8) *)

(* ===================================================================== *)
(** ** small image-free facts, restated word for word (   ) from my U_A04_head.v (         + the      split), whose own
       sources are the 11-15 P_dparams_head.v and          's mod16385_clang                                        *)
(* ===================================================================== *)
Fixpoint checkFrom4 (k : nat) (i : Z) (f : Z -> bool) : bool := match k with O => true | S k' => f i && checkFrom4 k' (i + 1) f end.
Lemma checkFrom4_sound : forall k i f, checkFrom4 k i f = true -> forall b, i <= b < i + Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros i f H b Hb; [lia|]. cbn [checkFrom4] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b i) as [->|NE]; [exact H1|]. apply (IH (i + 1) f H2). lia.
Qed.
Definition checkZ4 (k : Z) (f : Z -> bool) : bool := checkFrom4 (Z.to_nat k) 0 f.
Lemma checkZ4_sound : forall k f, checkZ4 k f = true -> forall b, 0 <= b < k -> f b = true.
Proof. intros k f H b Hb. apply (checkFrom4_sound (Z.to_nat k) 0 f H). rewrite Z2Nat.id by lia. lia. Qed.
Ltac enum_eq4 x k :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern x in l) in let R := (eval pattern x in r) in
    lazymatch L with ?gl _ => lazymatch R with ?gr _ =>
      let E := fresh "EB" in
      pose proof (checkZ4_sound k (fun y => Z.eqb (gl y) (gr y)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.
Ltac enum_bv4 x k := apply bv_eq; enum_eq4 x k.
Lemma lor_u16_4 : forall b0 b1, 0 <= b0 < 256 -> Z.lor (256 * b1) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0.
  assert (L : Z.land (256 * b1) b0 = 0).
  { replace b0 with (Z.land (Z.ones 8) b0) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; cbn; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. replace (256 * b1) with (b1 * 2^8) by (cbn; lia).
    rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.
Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb.
  pose proof (byte_cases (fun c => Z.eqb (bv_swrap 32 (Z.shiftl c 8) mod 18446744073709551616) (256 * c))
                ltac:(vm_compute; reflexivity) b Hb) as E1.
  cbv beta in E1. apply Z.eqb_eq in E1. rewrite E1. clear E1.
  rewrite (lor_u16_4 a b) by lia.
  set (X := a + 256 * b). assert (XR : 0 <= X < 65536) by (subst X; lia). clearbody X.
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia.
  rewrite (bv_wrap32_smallU (X * 65533)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824.
  assert (Q : (X * 65533) / 1073741824 = X / 16385 /\ 0 <= X / 16385 <= 3).
  { pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as M1.
    pose proof (Z.div_mod X 16385 ltac:(lia)) as D2.
    pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
    set (q1 := (X * 65533) / 1073741824) in *. set (r1 := (X * 65533) mod 1073741824) in *.
    set (q2 := X / 16385) in *. set (r2 := X mod 16385) in *.
    clearbody q1 r1 q2 r2. lia. }
  destruct Q as [Q QR]. rewrite Q.
  set (q := X / 16385) in *.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite (Z.shiftl_mul_pow2 q 14) by lia. rewrite (Z.mod_small (q * 2 ^ 14) 18446744073709551616) by lia.
  rewrite (lor_pow2 14 q q) by lia.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
  fold q in D2. change (2 ^ 14) with 16384 in *.
  rewrite (swrap32_id (X - (q + q * 16384))) by lia.
  rewrite (Z.mod_small (X - (q + q * 16384)) 18446744073709551616) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.
Lemma mod16385_clang4 : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a -
     Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                               18446744073709551615) 30) 14) 18446744073709551615)
           (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                                              18446744073709551615)) 30)) 18446744073709551615)))
     18446744073709551615) 65535
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb. rewrite <- (mod16385_clang a b Ha Hb).
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16).
  rewrite !Z.land_ones by lia. reflexivity.
Qed.

(** a byte store's bytes (         's AU_A11 walk le1_Z, restated,    ) *)
Lemma le1_Z : forall z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

Lemma snez_mod4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 18446744073709551616) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity|].
  assert (0 < rcv mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcv 0).
    - rewrite <- (Z.mod_add rcv 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  replace (0 <? rcv mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma snez_land4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? Z.land rcv 18446744073709551615) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact (snez_mod4 rcv R).
Qed.

(** a zero shadow byte at [A] (the u8ro hypothesis H) read in the CURRENT memory of an evtF goal, the read fact named RD.
    The stepper carries u8ro facts across the walk's stores itself (a2: H is already about the current memory); else H is
    transported by the munch from its memory (disjointness by lia from the context) *)
Ltac sh_rd_now H A RD :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ _ _ _ ?mx _) =>
    lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro _ ?m1 _ _ =>
      first
        [ constr_eq m1 mx;
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs mx A [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa A) H eq_refl ltac:(lia)
                        ltac:(rewrite Z.add_0_r; reflexivity)) as RD
        | lazymatch goal with HM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch _ m1 mx |- _ =>
            let H' := fresh "SHT" in
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_transport psegs _ m1 mx A [Z_to_bv 8 0] H HM
                          ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from length Z.of_nat Pos.of_succ_nat];
                                repeat split; lia)) as H';
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs mx A [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa A) H' eq_refl ltac:(lia)
                          ltac:(rewrite Z.add_0_r; reflexivity)) as RD
          end ]
    end
  end.

Section Seg.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).
  Hypothesis S1L : 0 <= S1.
  Hypothesis S1H : S1 + 536 <= 2^47.
  Hypothesis S18 : S1 mod 8 = 0.

  (** [au4_s0a] +0xb7c: the op index to the scratch slot s1+360 (one store, so that A_hnslotA.minvo_hnA closes it alone) *)
  Lemma au4_s0a : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w360 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    meminv psegs m -> rwc psegs m (S1 + 360) [K8 w360] -> rngF RNG (S1 + 360) 8 ->
    (forall m', munchF [(S1 + 360, S1 + 368)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (S1 + 360) [K8 x22] ->
       evtF psegs RNG Q (MSt (mkRr x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AU4_E1) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AU4_ENTRY) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros MI C360 R360 K. unfold AU4_ENTRY, AU4_E1 in *.
    pose proof (munch_refl [(S1 + 360, S1 + 368)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s6,360(s1) *)
    zstep.
    lazymatch goal with |- evtF _ _ _ (MSt _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rwc psegs mx (S1 + 360) _ |- _ => rename H into D360 end | idtac "no360"];
      first [lazymatch goal with H : meminv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munchF _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmonoF psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply K; [exact MU1| exact WM1| exact MI1| exact D360].
  Qed.

  (** [au4_s0b] +0xb80: S's first word (s1+504) := 0 ; want_def(V, &S) *)
  Lemma au4_s0b : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w504 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    meminv psegs m -> rwc psegs m (S1 + 504) [K8 w504] -> rngF RNG (S1 + 504) 8 ->
    (forall m', munchF [(S1 + 504, S1 + 512)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (S1 + 504) [K8 (wz 0)] ->
       evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz (S1 + 504))
                                x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_want_def) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AU4_E1) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros MI C504 R504 K. unfold AU4_E1, AU4_RET_WD in *.
    pose proof (munch_refl [(S1 + 504, S1 + 512)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd zero,504(s1) ; add a1,s1,504 ; mv a0,s10 ; jal want_def *)
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MSt _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rwc psegs mx (S1 + 504) _ |- _ => rename H into D504 end | idtac "no504"];
      first [lazymatch goal with H : meminv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munchF _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmonoF psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply K; [exact MU1| exact WM1| exact MI1| exact D504].
  Qed.

  (** [au4_s1] back from want_def (a0 = s): s2 := s ; dsl_u8(V) (the level byte) *)
  Lemma au4_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_U8A) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                             x10 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_dsl_u8) fc None m (segrom psegs)) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_WD)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros K. unfold AU4_RET_WD, AU4_RET_U8A in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* mv s2,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au4_s2] back from dsl_u8 (a0 = the level byte): s6 := it ; dsl_u8(V) (the strategy byte) *)
  Lemma au4_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_U8B) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x10 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_dsl_u8) fc None m (segrom psegs)) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_U8A)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros K. unfold AU4_RET_U8A, AU4_RET_U8B in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* mv s6,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au4_skip] +0xdf0: the two locals' shadow back to out of scope (0xf8) ; s8 := 1 ; s6 := the op index from s1+360 ;
      to the accounting tail's entry (s4 = the rc, untouched) *)
  Lemma au4_skip : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (SH : Z) (w360 : word) (b16 b18 : byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SH -> SH + 24 <= 2^47 -> (SH + 24 <= S1 \/ S1 + 536 <= SH) -> meminv psegs m ->
    rwc psegs m (S1 + 360) [K8 w360] -> rwc psegs m (SH + 16) [K1 b16] -> rwc psegs m (SH + 18) [K1 b18] ->
    rngF RNG (S1 + 360) 8 -> rngF RNG (SH + 16) 1 -> rngF RNG (SH + 18) 1 ->
    (forall m' (y10 : word), munchF [(SH + 16, SH + 17); (SH + 18, SH + 19)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (SH + 16) [K1 (Z_to_bv 8 (-8))] -> rwc psegs m' (SH + 18) [K1 (Z_to_bv 8 (-8))] ->
       rwc psegs m' (S1 + 360) [K8 w360] ->
       evtF psegs RNG Q (MSt (mkRr x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 w360 (wz SH) (wz 1) x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AU_TAIL_CLAMP) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 (wz SH) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AU4_SKIP) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros SHL SHH SA1 MI C360 C16 C18 R360 R16 R18 K. unfold AU4_SKIP, AU_TAIL_CLAMP in *.
    pose proof (munch_refl [(SH + 16, SH + 17); (SH + 18, SH + 19)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li a0,-8 ; sb a0,16(s7) ; sb a0,18(s7) (byte stores: le1_Z + mem_after_store, as          's au11_x) *)
    zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    zstep. rewrite ?le1_Z. try mem_after_store.
    (* j +0x2eb4 ; li s8,1 ; ld s6,360(s1) ; j +0x35e4 *)
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  (** [au4_s3] back from dsl_u8 (a0 = the strategy byte): s8 := it ; the two locals in scope (shadow 4 at F's shadow + 16 /
      + 18) ; pending.i := 0 and bits.i := 0 through their slots ; s4 := 2 ; s == NULL or sc_out == NULL -> the skip |
      dsl_hset(V, K_DEF, s, s, hn | DEF_USED) *)
  Lemma au4_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (SH PP PB pv sout hnv : Z) (j1 j2 : word)
      (b16 b18 : byte)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= SH -> SH + 24 <= 2^47 -> 0 <= PP -> PP + 4 <= 2^47 -> 0 <= PB -> PB + 4 <= 2^47 ->
    0 <= pv < 2^64 -> 0 <= sout < 2^64 -> 0 <= hnv < 2^64 -> meminv psegs m ->
    (* the cells apart (the image's sc_out below all of them; F's shadow, the two locals and the slot area pairwise apart) *)
    AddrAU.img_hi <= SH -> AddrAU.img_hi <= PP -> AddrAU.img_hi <= PB -> AddrAU.img_hi <= S1 ->
    (SH + 24 <= S1 \/ S1 + 536 <= SH) -> (SH + 24 <= PP \/ PP + 4 <= SH + 16) -> (SH + 24 <= PB \/ PB + 4 <= SH + 16) ->
    (PP + 4 <= PB \/ PB + 4 <= PP) -> (PP + 4 <= S1 \/ S1 + 536 <= PP) -> (PB + 4 <= S1 \/ S1 + 536 <= PB) ->
    rwc psegs m (S1 + 208) [K8 (wz PP)] -> rwc psegs m (S1 + 200) [K8 (wz PB)] ->
    rwc psegs m PP [K4 j1] -> rwc psegs m PB [K4 j2] -> rwc psegs m (SH + 16) [K1 b16] -> rwc psegs m (SH + 18) [K1 b18] ->
    rwc psegs m (S1 + 424) [K8 (wz ASpFrame.A_SCO_BASE)] -> rwc psegs m AddrAU.d_sc_out [K8 (wz sout)] ->
    rwc psegs m (S1 + 504) [K8 (wz hnv)] ->
    rngF RNG (S1 + 208) 8 -> rngF RNG (S1 + 200) 8 -> rngF RNG PP 4 -> rngF RNG PB 4 ->
    rngF RNG (SH + 16) 1 -> rngF RNG (SH + 18) 1 -> rngF RNG (S1 + 424) 8 -> rngF RNG AddrAU.d_sc_out 8 ->
    rngF RNG (S1 + 504) 8 ->
    (* s = NULL or sc_out = NULL: the skip with s4 = 2 *)
    (forall m' (y10 : word), pv = 0 \/ sout = 0 ->
       munchF [(SH + 16, SH + 17); (PP, PP + 4); (SH + 18, SH + 19); (PB, PB + 4)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (SH + 16) [K1 (Z_to_bv 8 4)] -> rwc psegs m' (SH + 18) [K1 (Z_to_bv 8 4)] ->
       rwc psegs m' PP [K4 (wz 0)] -> rwc psegs m' PB [K4 (wz 0)] ->
       evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 (wz PP) x12 x13 x14 x15 x16 x17
                                (wz pv) x19 (wz 2) x21 x22 (wz SH) x10 x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AU4_SKIP) fc None m' (segrom psegs))) ->
    (* both there: the dsl_hset call *)
    (forall m', pv <> 0 -> sout <> 0 ->
       munchF [(SH + 16, SH + 17); (PP, PP + 4); (SH + 18, SH + 19); (PB, PB + 4)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (SH + 16) [K1 (Z_to_bv 8 4)] -> rwc psegs m' (SH + 18) [K1 (Z_to_bv 8 4)] ->
       rwc psegs m' PP [K4 (wz 0)] -> rwc psegs m' PB [K4 (wz 0)] ->
       evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_HSET) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 3)
                                (wz pv) (wz pv) (wz (Z.lor hnv 256)) x15 x16 x17
                                (wz pv) x19 (wz 2) x21 x22 (wz SH) x10 x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_dsl_hset) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             (wz pv) x19 x20 x21 x22 (wz SH) x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_U8B)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros SHL SHH PPL PPH PBL PBH PVR SOR HNR MI ISH IPP IPB IS1 SA1 SAP SAB PPB PS1 BS1
      SPP SPB CPP CPB C16 C18 CSB CSO CHN RPP0 RPB0 RPP RPB R16 R18 RSB RSO RHN KS KC.
    unfold AU4_RET_U8B, AU4_RET_HSET, AU4_SKIP in *. unfold ASpFrame.A_SCO_BASE in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    pose proof (munch_refl [(SH + 16, SH + 17); (PP, PP + 4); (SH + 18, SH + 19); (PB, PB + 4)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* mv s8,a0 ; li a0,4 ; sb a0,16(s7) *)
    zstep. zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld a1,208(s1) ; sw zero,0(a1) ; sb a0,18(s7) *)
    zstep. zstep. zstep. rewrite ?le1_Z. try mem_after_store.
    (* ld a0,200(s1) ; sw zero,0(a0) ; li s4,2 ; beqz s2 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_t B0. try clear B0.
      eapply (KS _ _); [left; reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption|
                        eassumption].
    - brF_f B0. try clear B0.
      (* ld a0,424(s1) ; ld a0,1216(a0) ; beqz a0 *)
      zstep. zstep. zstep.
      destruct (Z.eq_dec sout 0) as [SZ|SNZ].
      + subst sout. brF_t B1. try clear B1.
        eapply (KS _ _); [right; reflexivity| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption|
                          eassumption].
      + brF_f B1. try clear B1.
        (* ld a0,504(s1) ; or a4,a0,256 ; li a1,3 ; mv a0,s10 ; mv a2,s2 ; mv a3,s2 ; jal dsl_hset *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        eapply (KC _); [exact PNZ| exact SNZ| eassumption| eassumption| eassumption| eassumption| eassumption| eassumption|
                        eassumption].
  Qed.

  (** [au4_s4] back from dsl_hset: and a0,s2,7 ; beqz (UBSan: s 8-aligned, the trap +0xc00 not taken) ; s5 := the shadow
      offset (slot s1+392) ; the shadow checks of next_in (+0), avail_in (+8, the partial-granule test +0x378c not taken) and
      next_out (+24) (zero shadow: the report stubs +0x3e2c / +0x3e34 not taken) with the stores next_in := 0,
      avail_in := 0 ; s9 := next_out's shadow address, kept in s1+160, &next_out in s1+168 ; next_out := sc_out ;
      dsl_u8(V) (the u16's low byte) *)
  Lemma au4_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv sout : Z) (w0 w8 w24 w160 w168 : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> 0 <= sout < 2^64 -> meminv psegs m ->
    (* the stream apart from the slot area, above the image, and apart from its own shadow (5 bytes from pv's) *)
    AddrAU.img_hi <= pv -> AddrAU.img_hi <= S1 -> (pv + 112 <= S1 \/ S1 + 536 <= pv) ->
    (Z.shiftr pv 3 + SHB + 5 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 5 <= S1 \/ S1 + 536 <= Z.shiftr pv 3 + SHB) ->
    rwc psegs m (S1 + 392) [K8 (wz SHB)] ->
    rwc psegs m pv [K8 w0] -> rwc psegs m (pv + 8) [K4 w8] -> rwc psegs m (pv + 24) [K8 w24] ->
    rwc psegs m (S1 + 160) [K8 w160] -> rwc psegs m (S1 + 168) [K8 w168] ->
    rwc psegs m (S1 + 424) [K8 (wz ASpFrame.A_SCO_BASE)] -> rwc psegs m AddrAU.d_sc_out [K8 (wz sout)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] ->
    rngF RNG (S1 + 392) 8 -> rngF RNG pv 8 -> rngF RNG (pv + 8) 4 -> rngF RNG (pv + 24) 8 ->
    rngF RNG (S1 + 160) 8 -> rngF RNG (S1 + 168) 8 -> rngF RNG (S1 + 424) 8 -> rngF RNG AddrAU.d_sc_out 8 ->
    rngF RNG (Z.shiftr pv 3 + SHB) 1 -> rngF RNG (Z.shiftr (pv + 8) 3 + SHB) 1 -> rngF RNG (Z.shiftr (pv + 24) 3 + SHB) 1 ->
    (forall m' (y11 y25 : word),
       munchF [(pv, pv + 8); (pv + 8, pv + 12); (S1 + 160, S1 + 168); (S1 + 168, S1 + 176); (pv + 24, pv + 32)] m m' ->
       wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' pv [K8 (wz 0)] -> rwc psegs m' (pv + 8) [K4 (wz 0)] -> rwc psegs m' (pv + 24) [K8 (wz sout)] ->
       rwc psegs m' (S1 + 160) [K8 (wz (Z.shiftr (pv + 24) 3 + SHB))] -> rwc psegs m' (S1 + 168) [K8 (wz (pv + 24))] ->
       evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_U8C) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) y11 x12 x13 x14 x15 x16 x17
                                (wz pv) x19 x20 (wz SHB) x22 x23 x24 y25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_dsl_u8) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_HSET)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PV0 PVH PV8 SOR MI IPV IS1 PVS SHP SHS CSH C0 C8 C24 C160 C168 CSB CSO SH0 SH8 SH24
      RSH R0 R8 R24 R160 R168 RSB RSO RS0 RS8 RS24 K.
    unfold AU4_RET_HSET, AU4_RET_U8C in *. unfold ASpFrame.A_SCO_BASE in *.
    pose proof (Z.shiftr_nonneg pv 3) as Q0.
    assert (S8E : Z.shiftr (pv + 8) 3 = Z.shiftr pv 3 + 1) by (rewrite <- (shr3_add pv 1) by lia; f_equal; lia).
    assert (S24E : Z.shiftr (pv + 24) 3 = Z.shiftr pv 3 + 3) by (rewrite <- (shr3_add pv 3) by lia; f_equal; lia).
    assert (E0 : 8 * Z.shiftr pv 3 <= pv).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr pv 3 + SHB)) SH0 eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD0.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12); (S1 + 160, S1 + 168); (S1 + 168, S1 + 176); (pv + 24, pv + 32)] m)
      as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* and a0,s2,7 ; beqz a0 (UBSan: not taken) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia.
    first [ (brF_t U1; try clear U1) | (zstep; brF_t U1; try clear U1) ].
    (* srl a0,s2,0x3 ; ld s5,392(s1) ; add a0,a0,s5 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep.
    first [ (brF_t B0; try clear B0)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* sd zero,0(s2) *)
    zstep.
    sh_rd_now SH8 (Z.shiftr (pv + 8) 3 + SHB) RD8.
    (* add a0,s2,8 ; srl a1,a0,0x3 ; add a1,a1,s5 ; lb a1,0(a1) ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep.
    first [ (brF_t B1; try clear B1)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* sw zero,8(s2) *)
    zstep.
    sh_rd_now SH24 (Z.shiftr (pv + 24) 3 + SHB) RD24.
    (* add a0,s2,24 ; srl s9,a0,0x3 ; add s9,s9,s5 ; lbu a1,0(s9) ; beqz a1 *)
    zstep. zstep. zstep. zstep. zstep.
    first [ (brF_t B2; try clear B2)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* sd s9,160(s1) ; sd a0,168(s1) ; ld a0,424(s1) ; ld a0,1216(a0) ; sd a0,24(s2) ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (K _ _ _); eassumption.
  Qed.

  (** [au4_s5] back from dsl_u8 (a0 = the u16's low byte): s3 := it ; dsl_u8(V) (the high byte) *)
  Lemma au4_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_U8D) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) x11 x12 x13 x14 x15 x16 x17
                             x18 x10 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_dsl_u8) fc None m (segrom psegs)) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_U8C)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros K. unfold AU4_RET_U8C, AU4_RET_U8D in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* mv s3,a0 ; mv a0,s10 ; jal dsl_u8 *)
    zstep. zstep. zstep. exact K.
  Qed.

  (** [au4_s6] back from dsl_u8 (a0 = the high byte c1; s3 = the low byte c0, s6 = the level byte b0, s8 = the strategy
      byte b1, s5 = the shadow offset): &avail_out to s1+232, its shadow address to s1+152 ; the shadow check of avail_out
      (+32; the partial-granule test +0x379c not taken) ; clang's inlined arithmetic: level = b0 mod 11 - 1 into s6,
      strategy = b1 mod 5 into s8, oc = (c0 + 256 c1) mod 16385 into s5 (dsl_bounded(V, 16384) inlined) ;
      avail_out := oc ; deflateParams(s, level, strategy) *)
  Lemma au4_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv b0 b1 c0 c1 : Z) (w32 w152 w232 : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x23 x25 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= c0 < 256 -> 0 <= c1 < 256 ->
    meminv psegs m ->
    (pv + 112 <= S1 \/ S1 + 536 <= pv) ->
    (Z.shiftr pv 3 + SHB + 5 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 5 <= S1 \/ S1 + 536 <= Z.shiftr pv 3 + SHB) ->
    rwc psegs m (pv + 32) [K4 w32] -> rwc psegs m (S1 + 152) [K8 w152] -> rwc psegs m (S1 + 232) [K8 w232] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rngF RNG (pv + 32) 4 -> rngF RNG (S1 + 152) 8 -> rngF RNG (S1 + 232) 8 -> rngF RNG (Z.shiftr (pv + 32) 3 + SHB) 1 ->
    (forall m' (w5 w6 w8 y13 y14 : word),
       w6 = wz (b0 mod 11 - 1) -> w8 = wz (b1 mod 5) -> w5 = wz ((c0 + 256 * c1) mod 16385) ->
       munchF [(S1 + 232, S1 + 240); (S1 + 152, S1 + 160); (pv + 32, pv + 36)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (S1 + 232) [K8 (wz (pv + 32))] -> rwc psegs m' (S1 + 152) [K8 (wz (Z.shiftr (pv + 32) 3 + SHB))] ->
       rwc psegs m' (pv + 32) [K4 w5] ->
       evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_PARAMS) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) w6 w8 y13 y14 x15 x16 x17
                                (wz pv) (wz c0) x20 w5 w6 x23 w8 x25 (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_deflateParams) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz c1) x11 x12 x13 x14 x15 x16 x17
                             (wz pv) (wz c0) x20 (wz SHB) (wz b0) x23 (wz b1) x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_U8D)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PV0 PVH PV8 B0R B1R C0R C1R MI PVS SHP SHS C32 C152 C232 SH32 R32 R152 R232 RS32 K.
    unfold AU4_RET_U8D, AU4_RET_PARAMS in *.
    pose proof (Z.shiftr_nonneg pv 3) as Q0.
    assert (S32E : Z.shiftr (pv + 32) 3 = Z.shiftr pv 3 + 4) by (rewrite <- (shr3_add pv 4) by lia; f_equal; lia).
    assert (E0 : 8 * Z.shiftr pv 3 <= pv).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    pose proof (munch_refl [(S1 + 232, S1 + 240); (S1 + 152, S1 + 160); (pv + 32, pv + 36)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* add a1,s2,32 ; sd a1,232(s1) ; srl a1,a1,0x3 ; add a1,a1,s5 ; sd a1,152(s1) *)
    zstep. zstep. zstep. zstep. zstep.
    sh_rd_now SH32 (Z.shiftr (pv + 32) 3 + SHB) RD32.
    (* lb a1,0(a1) ; beqz a1 *)
    zstep. zstep.
    first [ (brF_t B0; try clear B0)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* +0xc9c .. +0xd20: zext.b a1,s6 ; li a2,117 ; zext.b a3,s8 ; mul ; li a2,205 ; mul ; sllw a0,a0,8 ; or a0,a0,s3 ;
       lui a3,0x10 ; addw a3,a3,-3 ; srl a1,a1,8 ; srl a2,a2,10 ; mul a3,a0,a3 ; subw a4,s8,a2 ; sll a2,a2,2 ;
       subw a4,a4,a2 ; srlw a2,a3,30 ; srl a3,a3,30 ; sll a3,a3,14 ; or a2,a3,a2 ; subw a3,s6,a1 ; sll a3,a3,56 ;
       srl a3,a3,57 ; add a1,a3,a1 ; li a3,11 ; zext.b s8,a4 ; subw a0,a0,a2 ; srl a1,a1,3 ; sll a0,a0,48 ;
       mul a1,a1,a3 ; srl s5,a0,48 ; subw a0,s6,a1 ; zext.b s6,a0 ; add s6,s6,-1  (34 steps,       short runs) *)
    (*      (a4: the last do 4 zstep took 2.27 s u): five runs of 5, then single steps up to srl s5,a0,48 (step 31), the
       u16 mod 16385 identity right there (it shrinks the big term), then the last three *)
    do 5 zstep. do 5 zstep. do 5 zstep. do 5 zstep. do 5 zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    (* the footprint stepper leaves the mod form (a3): mod16385_clang; the land form kept as a fallback *)
    first [ rewrite (mod16385_clang c0 c1) by lia
          | rewrite (mod16385_clang4 c0 c1) by lia
          | idtac "au4_s6: neither mod16385 form matched" ].
    zstep. zstep. zstep.
    (* sw s5,32(s2) ; mv a0,s2 ; mv a1,s6 ; mv a2,s8 ; jal deflateParams *)
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [| | | eassumption| eassumption| eassumption| eassumption| eassumption| eassumption].
    - enum_bv4 b0 256.
    - enum_bv4 b1 256.
    - reflexivity.
  Qed.

  (** [au4_s7] back from deflateParams (a0 = rc): s3 := rc ; s4 := &pending.i (slot s1+208) ; s9 := &bits.i (slot s1+200) ;
      deflatePending(s, &pending.i, &bits.i) *)
  Lemma au4_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv PP PB : Z) (rcw : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= PP < 2^64 -> 0 <= PB < 2^64 ->
    rwc psegs m (S1 + 208) [K8 (wz PP)] -> rwc psegs m (S1 + 200) [K8 (wz PB)] ->
    rngF RNG (S1 + 208) 8 -> rngF RNG (S1 + 200) 8 ->
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_PEND) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) (wz PP) (wz PB) x13 x14 x15 x16 x17
                             (wz pv) rcw (wz PP) x21 x22 x23 x24 (wz PB) (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_deflatePending) fc None m (segrom psegs)) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                             (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_PARAMS)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PPR PBR CPP CPB RPP RPB K. unfold AU4_RET_PARAMS, AU4_RET_PEND in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* mv s3,a0 ; mv a0,s2 ; ld s4,208(s1) ; mv a1,s4 ; ld s9,200(s1) ; mv a2,s9 ; jal deflatePending *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  (** [au4_s8] back from deflatePending: a5 := pending.i ; a6 := bits.i (32-bit loads through s4 / s9) ;
      dsl_note(V, fmt, level, strategy, rc, pending, bits) *)
  Lemma au4_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (PP PB pend bits : Z) (lvw stw rcw : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x23 x27 x28 x29 x30 x31 : word),
    0 <= PP -> PP + 4 <= 2^47 -> 0 <= PB -> PB + 4 <= 2^47 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
    rwc psegs m PP [K4 (wz pend)] -> rwc psegs m PB [K4 (wz bits)] -> rngF RNG PP 4 -> rngF RNG PB 4 ->
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU4_FMT)
                             lvw stw rcw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend))
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz bits)) x17
                             x18 rcw (wz PP) x21 lvw x23 stw (wz PB) (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_dsl_note) fc None m (segrom psegs)) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             x18 rcw (wz PP) x21 lvw x23 stw (wz PB) (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_PEND)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PPL PPH PBL PBH PR BR CPP CPB RPP RPB K. unfold AU4_RET_PEND, AU4_RET_NOTE, AU4_FMT in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* lw a5,0(s4) ; lw a6,0(s9) ; auipc a0 ; add a1,a0,-1528 ; mv a0,s10 ; mv a2,s6 ; mv a3,s8 ; mv a4,s3 ; jal dsl_note *)
    do 5 zstep. do 4 zstep. exact K.
  Qed.

  (** [au4_s9] back from the note: s9 := avail_out's shadow address (slot s1+152) ; its shadow check (the partial-granule
      test +0x37b0 not taken) ; s6 := &avail_out (s1+232) ; a0 := avail_out ; s4 := &next_out (s1+168) ; s8 := next_out's
      shadow address (s1+160) ; avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out) | +0xdbc *)
  Lemma au4_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv oc ao sout : Z) (rcw : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> 0 <= ao <= oc -> oc < 2^31 -> 0 <= sout < 2^64 ->
    rwc psegs m (S1 + 152) [K8 (wz (Z.shiftr (pv + 32) 3 + SHB))] -> rwc psegs m (S1 + 232) [K8 (wz (pv + 32))] ->
    rwc psegs m (S1 + 168) [K8 (wz (pv + 24))] -> rwc psegs m (S1 + 160) [K8 (wz (Z.shiftr (pv + 24) 3 + SHB))] ->
    rwc psegs m (pv + 32) [K4 (wz ao)] ->
    rwc psegs m (S1 + 424) [K8 (wz ASpFrame.A_SCO_BASE)] -> rwc psegs m AddrAU.d_sc_out [K8 (wz sout)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rngF RNG (S1 + 152) 8 -> rngF RNG (S1 + 232) 8 -> rngF RNG (S1 + 168) 8 -> rngF RNG (S1 + 160) 8 ->
    rngF RNG (pv + 32) 4 -> rngF RNG (S1 + 424) 8 -> rngF RNG AddrAU.d_sc_out 8 ->
    rngF RNG (Z.shiftr (pv + 32) 3 + SHB) 1 ->
    (oc <= ao ->
       evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz ao) x11 x12 x13 x14 x15 x16 x17
                                (wz pv) rcw (wz (pv + 24)) (wz oc) (wz (pv + 32)) x23 (wz (Z.shiftr (pv + 24) 3 + SHB))
                                (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz vA) x27 x28 x29 x30 x31)
                          F (wz AU4_MSG) fc None m (segrom psegs))) ->
    (ao < oc ->
       evtF psegs RNG Q (MSt (mkRr (wz AU4_MSG) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz AU4_OUT) rcw (wz sout) (wz (oc - ao))
                                x15 x16 x17
                                (wz pv) rcw (wz (pv + 24)) (wz oc) (wz (pv + 32)) x23 (wz (Z.shiftr (pv + 24) 3 + SHB))
                                (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_dsl_report) fc None m (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             (wz pv) rcw x20 (wz oc) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_NOTE)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PV0 PVH PV8 AOR OCR SOR C152 C232 C168 C160 C32 CSB CSO SH32 R152 R232 R168 R160 R32 RSB RSO RS32
      KS KR.
    unfold AU4_RET_NOTE, AU4_MSG, AU4_OUT in *. unfold ASpFrame.A_SCO_BASE in *.
    pose proof (Z.shiftr_nonneg (pv + 32) 3) as Q32.
    assert (E32 : 8 * Z.shiftr (pv + 32) 3 <= pv + 32).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr (pv + 32) 3 + SHB)) SH32 eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD32.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* ld s9,152(s1) ; lb a0,0(s9) ; beqz a0 *)
    zstep. zstep. zstep.
    first [ (brF_t B0; try clear B0)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* ld s6,232(s1) ; lw a0,0(s6) *)
    zstep. zstep. rewrite (sx32_small ao) by lia.
    (* ld s4,168(s1) ; ld s8,160(s1) ; bgeu a0,s5 *)
    zstep. zstep. zstep.
    destruct (Z_le_gt_dec oc ao) as [GE|LT].
    - brF_t B1. try clear B1. apply KS. exact GE.
    - brF_f B1. try clear B1.
      (* ld a1,424(s1) ; ld a3,1216(a1) ; subw a4,s5,a0 ; auipc a0 ; add a1,a0,-1924 ; mv a0,s10 ; mv a2,s3 ; jal dsl_report *)
      do 4 zstep. do 4 zstep. rewrite (swrap32_id (oc - ao)) by lia.
      apply KR; lia.
  Qed.

  (** [au4_s10] +0xdbc: note_msg(V, s) *)
  Lemma au4_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv : Z)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegs RNG Q (MSt (mkRr (wz AU4_RET_MSG) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                             (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                       F (wz AddrAU.f_note_msg) fc None m (segrom psegs)) ->
    (evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                        F (wz AU4_MSG) fc None m (segrom psegs))
     /\ evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 (wz pv) x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                           F (retpc (wz AU4_MSG)) fc None m (segrom psegs))).
  Proof.
    intros until x31. intros K. unfold AU4_MSG, AU4_RET_MSG in *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    (* mv a0,s10 ; mv a1,s2 ; jal note_msg *)
    split; zstep; zstep; zstep; exact K.
  Qed.

  (** [au4_s11] back from note_msg: the shadow check of next_out (the report stub +0x3e38 not taken) ; next_out := 0 ;
      the shadow check of avail_out (the partial-granule test +0x37c4 not taken) ; s5 := F + 160 back (slot s1+368) ;
      avail_out := 0 ; s4 := (rc != 0) ; on to +0xdf0 (au4_skip) *)
  Lemma au4_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcv F160 : Z) (w24 w32 : word)
      (y1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> -2^31 <= rcv < 2^31 -> 0 <= F160 < 2^64 -> meminv psegs m ->
    (* the cursor words apart from avail_out's shadow byte (the heap block is not shadow memory) *)
    (Z.shiftr (pv + 32) 3 + SHB + 1 <= pv + 24 \/ pv + 40 <= Z.shiftr (pv + 32) 3 + SHB) ->
    (pv + 112 <= S1 \/ S1 + 536 <= pv) ->
    rwc psegs m (pv + 24) [K8 w24] -> rwc psegs m (pv + 32) [K4 w32] -> rwc psegs m (S1 + 368) [K8 (wz F160)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rngF RNG (pv + 24) 8 -> rngF RNG (pv + 32) 4 -> rngF RNG (S1 + 368) 8 ->
    rngF RNG (Z.shiftr (pv + 24) 3 + SHB) 1 -> rngF RNG (Z.shiftr (pv + 32) 3 + SHB) 1 ->
    (forall m' (y10 : word), munchF [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmonoF psegs m m' -> meminv psegs m' ->
       rwc psegs m' (pv + 24) [K8 (wz 0)] -> rwc psegs m' (pv + 32) [K4 (wz 0)] -> rwc psegs m' (S1 + 368) [K8 (wz F160)] ->
       evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                (wz pv) (wz rcv) (wz (if rcv =? 0 then 0 else 1)) (wz F160) (wz (pv + 32)) x23
                                (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz vA) x27 x28 x29 x30 x31)
                          F (wz AU4_SKIP) fc None m' (segrom psegs))) ->
    evtF psegs RNG Q (MSt (mkRr y1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                             (wz pv) (wz rcv) (wz (pv + 24)) x21 (wz (pv + 32)) x23
                             (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz vA) x27 x28 x29 x30 x31)
                       F (retpc (wz AU4_RET_MSG)) fc None m (segrom psegs)).
  Proof.
    intros until x31. intros PV0 PVH PV8 RR FR MI SAP PVS C24 C32 C368 SH24 SH32 R24 R32 R368 RS24 RS32 K.
    unfold AU4_RET_MSG, AU4_SKIP in *.
    pose proof (Z.shiftr_nonneg (pv + 24) 3) as Q24. pose proof (Z.shiftr_nonneg (pv + 32) 3) as Q32.
    assert (E24 : 8 * Z.shiftr (pv + 24) 3 <= pv + 24).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    assert (E32 : 8 * Z.shiftr (pv + 32) 3 <= pv + 32).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Z.mul_div_le. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro_read psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr (pv + 24) 3 + SHB)) SH24 eq_refl ltac:(lia)
                  ltac:(rewrite Z.add_0_r; reflexivity)) as RD24.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even by (cbn; lia).
    pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lbu a0,0(s8) ; beqz a0 *)
    zstep. zstep.
    first [ (brF_t B0; try clear B0)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* sd zero,0(s4) *)
    zstep.
    (* avail_out's shadow byte read in the memory after the store *)
    sh_rd_now SH32 (Z.shiftr (pv + 32) 3 + SHB) RD32.
    (* lb a0,0(s9) ; ld s5,368(s1) ; beqz a0 *)
    zstep. zstep. zstep.
    first [ (brF_t B1; try clear B1)
          | lazymatch goal with |- evtF ?s ?r ?q (MSt ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
              change (evtF s r q (MSt R Fr a x y z w)) end
          | idtac ].
    (* sw zero,0(s6) ; snez s4,s3 *)
    zstep. zstep.
    rewrite ?(snez_mod4 rcv RR), ?(snez_land4 rcv RR).
    eapply (K _ _); eassumption.
  Qed.
End Seg.
