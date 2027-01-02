(* ZIB_A, arm group Type (g-residue,           ): TYPE's NEEDBITS(3) at +0x934 on the dsl ASan image. bits > 2 goes
   straight to the switch (+0x990); else one PULLBYTE: have <> 0 takes the byte at next (its shadow byte checked: an
   addressable k, the fast path when k = 0, the slow path's `bge` back to the load when k <> 0), next++ in the frame
   slot (s7), bits |= 8 (= bits + 8, bits <= 2), have--, hold += byte << bits; have = 0 calls in() (+0x940).
   zlib 1.4 (unit-d           , read off                                 ): from + 0x938, bits > 2 to the switch
   + 0x998; else `mv s6,a2` (put saved in s6 across the pull; `mv a2,s6` at + 0x994 restores it), have <> 0 to the
   byte + 0x960 (next++ stored first, then the shadow byte; k <> 0: the slow check + 0x2474 back to + 0x980); have = 0:
   in_desc from frame 432, `mv a1,s7`, `jalr s10` (ra + 0x954); in() returned 0: the refusal stub + 0x2750
   (IbIn6a.pcb_innull2). 1.3.1 called in() through a fixed address with in_desc in s9. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Type1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbIn6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

Definition ityS_C : cfg := CFG [] [] [] [ty_sw] [].

(** bits > 2: straight to the switch *)
Lemma type_nb_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 18 = zw bits -> 2 < bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_nb) M s6a_rom) (mkst R' (zw ty_sw) M s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H18 Hb. unfold ty_nb, ty_sw.
  symexF s6a_segs ityS_C 10%nat [true] (@nil (option expr)) [(18, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x938))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

(** bits <= 2, have <> 0: one PULLBYTE. The byte x = next lies in a range [P, P + L) with shz shadow (an input buffer);
    next's slot NF + 32 and that range are LayoutA ranges *)
Lemma type_nb_byte : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
    (NF x hold bits have b P L PUT : Z),
  getr R 23 = zw (NF + 32) -> getr R 25 = zw SHB -> getr R 27 = zw hold -> getr R 18 = zw bits ->
  getr R 21 = zw have -> getr R 12 = zw PUT ->
  0 < NF < 2 ^ 47 -> 0 <= hold < 2 ^ 64 -> 0 <= bits <= 2 -> 0 < have < 2 ^ 31 -> 0 <= b < 256 ->
  0 <= PUT < 2 ^ 64 ->
  0 <= P -> 0 < L -> P + L <= 2 ^ 47 -> P <= x < P + L -> hold + b * 2 ^ bits < 2 ^ 64 ->
  LayoutA.amem_rng P L -> LayoutA.amem_rng NF 64 -> (P + L <= NF + 32 \/ NF + 40 <= P) ->
  shz s6a_segs M P L -> cell s6a_segs M (NF + 32) 8 x -> cell s6a_segs M x 1 b ->
  (forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None) ->
  rng RNG (NF + 32) 8 -> rng RNG P L -> rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_nb) M s6a_rom)
                (mkst R' (zw ty_sw) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
    /\ getr R' 27 = zw (hold + b * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ getr R' 12 = zw PUT
    /\ (forall q, reg_in q [10; 11; 12; 18; 21; 22; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF x hold bits have b P L PUT H23 H24 H26 H18 H21 H12 HNF Hh Hb Hhv Hbb HPUT HP HL HPL Hx Hov AmP AmN
    DPN Zp Cnx Cb WN Rn Rp Rsh.
  unfold SHB in H24. unfold ty_nb, ty_sw.
  pose proof (shadow_of_range x ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in Rx.
  destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
  assert (OR8 : Z.lor bits 8 = bits + 8).
  { destruct (Z.eq_dec bits 0) as [->|]; [reflexivity|]. destruct (Z.eq_dec bits 1) as [->|]; [reflexivity|].
    replace bits with 2 by lia. reflexivity. }
  destruct (Z.eq_dec k 0) as [-> | Hk0].
  - symexF s6a_segs ityS_C 30%nat [false; true; true] [RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat);
       (12, EVar 36%nat)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^47); (38%nat, 256)]
      NoRegions [NF + 32; hold; bits; have; PUT; x; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x938))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BYTE0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B0" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G26" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G18" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    symexF s6a_segs ityS_C 30%nat [false; true; false; false] [RVal (EVar 37%nat); RVal (EVar 39%nat); RVal (EVar 38%nat)]
      [(23, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 34%nat); (21, EVar 35%nat);
       (12, EVar 36%nat)]
      [(32%nat, 2^48); (33%nat, 2^64); (34%nat, 3); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^47); (38%nat, 256);
       (39%nat, 8)]
      NoRegions [NF + 32; hold; bits; have; PUT; x; b; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x938))) M s6a_rom) R' HR Hfr Hms.
    all: try exact Rk.
    all: try sh_sep.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BYTE1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-B1" T end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by lia; lia
                                                             | match goal with |- ?G => idtac "G26b" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [rewrite OR8; reflexivity | f_equal; lia
                                                             | match goal with |- ?G => idtac "G18b" G end; fail]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** bits <= 2, have = 0: in(in_desc, &next). zlib 1.4 (unit-d           ): `mv s6,a2`, in_desc from frame 432,
    `mv a1,s7`, `jalr s10` at + 0x950 (ra = + 0x954); 1.3.1: in_desc in s9 and in() at a fixed address *)
Definition ty_inret : Z := (addr! (AddrA.f_inflateBack + 0x954)).
Definition ityI_C : cfg := CFG [] [] [] [AddrA.f_ib_in] [].

Lemma type_nb_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP bits PUT : Z),
  getr R 9 = zw FA -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in -> getr R 18 = zw bits ->
  getr R 21 = zw 0 -> getr R 12 = zw PUT ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 -> 0 <= bits <= 2 -> 0 <= PUT < 2 ^ 64 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_nb) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw ty_inret /\ getr R' 22 = zw PUT
    /\ (forall q, reg_in q [1; 10; 11; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP bits PUT H9 H23 H26 H18 H21 H12 HFA HNF HC Hb HPUT C432 Rf. unfold ty_nb, ty_inret.
  symexF s6a_segs ityI_C 20%nat [false; false] [RVal (EVar 36%nat)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in); (18, EVar 34%nat); (21, ELit 0); (12, EVar 35%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 3); (35%nat, 2^64); (36%nat, 2^63)]
    NoRegions [FA; NF + 32; bits; PUT; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x938))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CALL" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** in() returned: n <> 0 to the PULLBYTE (+0x95c) with have = n; n = 0 to the refusal stub *)
Definition ty_pb : Z := (addr! (AddrA.f_inflateBack + 0x960)).
Definition ityP_C : cfg := CFG [] [] [] [ty_pb] [].
(* zlib 1.4 (unit-d           ): TYPE's refusal stub is + 0x2750 (IbIn6a.pcb_innull2; + 0x2720 is TABLE's) *)
Definition ityR_C : cfg := CFG [] [] [] [IbIn6a.pcb_innull2] [].

Lemma type_inret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (n : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_inret) M s6a_rom) (mkst R' (zw ty_pb) M s6a_rom)
    /\ getr R' 21 = zw n /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R n H10 Hn. unfold ty_inret, ty_pb.
  symexF s6a_segs ityP_C 10%nat [true] (@nil (option expr)) [(10, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [n] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x954))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETOK" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

Lemma type_inret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ty_inret) M s6a_rom) (mkst R' (zw IbIn6a.pcb_innull2) M s6a_rom)
    /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R H10. unfold ty_inret, IbIn6a.pcb_innull2.
  symexF s6a_segs ityR_C 10%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x954))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RETNULL" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.
End FXG.
