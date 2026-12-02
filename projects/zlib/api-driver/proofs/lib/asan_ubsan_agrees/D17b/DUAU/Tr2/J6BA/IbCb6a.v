(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template               (md5         ) with the patch list                         (28 patches). ib_in_run: the statement stands, the three branch lists and the .got value are the both image's. ib_out: the internal statements ib_out_head, ib_out_trip, ib_out_loop, ib_out_tail are RE-STATED for the both register file (h is loaded from cp + 40 at every trip, three UBSan checks of the cursor at every trip); ib_out_run keeps its premises and memory facts, its kept-register list gains x28 and x29 (                     ). *)
(* reloc14 b46f5cece09a0b7b913046b4b2301749 *)
(* ZIB_A, A-CB (g-residue,           ): dsl.c's inflateBack callbacks ib_in / ib_out on the dsl ASan image (set 16;
   AddrA) as SymEx2 runs (msteps), the ASan twin of              On ASan each callback has a 16-byte frame (ra at
   sp - 8), reads the shadow base through its .got slot, and checks the shadow byte before every ctx access (and, in
   ib_out, before every window byte); ib_out stores h at every trip (                , Callbacks). The checks read
   all-zero shadow over the ctx (one shz0 over its 48 bytes) and over `next`'s slot (the caller's frame poisoning
   leaves next's shadow byte 0), through D6A/ShadowSym. The model: DslSpec/ZArmsGen.ib_in / ib_out over the ctx cells
   (in @0, in_n @8, served @12, total @16, calls @24, stopped @32, pad @36, h @40). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac rest := lazymatch goal with |- @ex _ _ => idtac | |- _ =>
  first [brc | mlia | (rewrite ?land7_mod8 by lia; first [brc | mlia]) | ub_nullkeep | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_in(ctx = cp, &next = np): served once; the memory after the call (ra at sp - 8, then IbCb6p's) *)
Definition ibin_mem (M : word -> option byte) (sp : Z) (ra : word) (cp np inp : Z) (served : bool) (bs : list Z)
  : word -> option byte :=
  let M1 := wbytes M (zw (sp - 8)) (Z_to_le_bytes 8 (bv_unsigned ra)) in
  if served then M1
  else match bs with
       | [] => M1
       | _ :: _ => wbytes (wbytes M1 (zw (cp + 12)) (Z_to_le_bytes 4 1)) (zw np) (Z_to_le_bytes 8 inp)
       end.

Lemma ib_in_run : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp cp np inp : Z) (served : bool) (bs : list Z)
                         (ra : word),
  getr R 10 = zw cp -> getr R 11 = zw np -> getr R 1 = ra -> ret_ok ra -> getr R 2 = zw sp ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 < np -> np mod 8 = 0 -> np + 8 < 2 ^ 59 ->
  AddrAU.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  0 <= inp < 2 ^ 64 -> zlength bs < 2 ^ 31 ->
  cell s6a_segs M cp 8 inp -> cell s6a_segs M (cp + 8) 4 (zlength bs) ->
  cell s6a_segs M (cp + 12) 4 (if served then 1 else 0) ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  shz0 s6a_segs M cp 48 -> cell s6a_segs M (shadow_of np) 1 0 ->
  (* what the run writes (ra's slot, served, *np) is apart from what it reads after *)
  (sp <= cp \/ cp + 48 <= sp - 8) -> (sp <= np \/ np + 8 <= sp - 8) -> (cp + 48 <= np \/ np + 8 <= cp) ->
  (shadow_of cp + 6 <= sp - 8 \/ sp <= shadow_of cp) -> (shadow_of np + 1 <= sp - 8 \/ sp <= shadow_of np) ->
  (shadow_of cp + 6 <= cp \/ cp + 48 <= shadow_of cp) -> (shadow_of np + 1 <= cp \/ cp + 48 <= shadow_of np) ->
  (forall x : word, sp - 8 <= bv_unsigned x < sp -> M x <> None) ->
  (forall x : word, cp + 12 <= bv_unsigned x < cp + 16 -> M x <> None) ->
  (forall x : word, np <= bv_unsigned x < np + 8 -> M x <> None) ->
  rng RNG (sp - 16) 16 -> rng RNG cp 48 -> rng RNG np 8 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  rng RNG (cp / 2 ^ 3 + 2147450880) 6 -> rng RNG (np / 2 ^ 3 + 2147450880) 1 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw AddrAU.f_ib_in) M s6a_rom)
                    (mkst R' ra (ibin_mem M sp ra cp np inp served bs) s6a_rom)
    /\ getr R' 10 = zw (zlength (snd (ZArmsGen.ib_in (served, bs))))
    /\ (forall k, reg_in k [10; 12; 13; 14; 15; 16; 17]%bv = false -> getr R' k = getr R k).
Proof.
  intros RNG M R sp cp np inp served bs ra H10 H11 H1 HRA H2 Hcp0 Hcpa Hcp1 Hnp0 Hnpa Hnp1 Hsp Hspa Hinp Hbs
    C0 C8 C12 CG CV Zc Zn D1 D2 D3 D4 D5 D6 D7 WS W12 WN Rsp Rcp Rnp Rimg Rcs Rns.
  subst ra. symex_pc_lit.
  assert (BL0 : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (shadow_of_range cp ltac:(lia)) as Rc. pose proof (shadow_of_range np ltac:(lia)) as Rn.
  assert (E8 : (cp + 8) / 2 ^ 3 = cp / 2 ^ 3 + 1) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  assert (E12 : (cp + 12) / 2 ^ 3 = cp / 2 ^ 3 + 1) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  rewrite !shadow_of_div in Rc, Rn, Zn, D4, D5, D6, D7.
  unfold A_SHGOT, A_SHVAR, SHB in *.
  destruct served.
  - symexF s6a_segs (CFG [] [] [EVar 1%nat] [] []) 40%nat [false; false; false; false]
      [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 1); RVal (EVar 1%nat)]
      [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat)] [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^59)]
      NoRegions [sp; cp; np] NoVals F0 F0' RNG
      (mkst R (zw AddrAU.f_ib_in) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (rewrite Z.add_0_l; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_IN1" G end.
    exists R'. split; [cbn [ibin_mem]; first [exact Hms | match type of Hms with ?T => idtac "HMS1" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFR1" T end; fail].
  - destruct bs as [|b0 bs'].
    + change (zlength (@nil Z)) with 0 in C8.
      symexF s6a_segs (CFG [] [] [EVar 1%nat] [] []) 40%nat [false; false; false; true; false; true]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 1%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat)] [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^59)]
        NoRegions [sp; cp; np] NoVals F0 F0' RNG
        (mkst R (zw AddrAU.f_ib_in) M s6a_rom) R' HR Hfr Hms.
      all: try sh_rd. all: try side. all: rest.
      all: try (rewrite Z.add_0_l; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_IN2" G end.
      exists R'. split; [cbn [ibin_mem]; first [exact Hms | match type of Hms with ?T => idtac "HMS2" T end; fail]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFR2" T end; fail].
    + assert (BLc : 0 < zlength (b0 :: bs')) by (unfold zlength; cbn [length]; lia).
      symexF s6a_segs (CFG [] [] [EVar 1%nat] [] []) 60%nat [false; false; false; true; false; false; false; false; false; false; false]
        [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 1%nat)]
        [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat)]
        [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^59); (35%nat, 2^31); (36%nat, 2^64)]
        NoRegions [sp; cp; np; zlength (b0 :: bs'); inp] NoVals F0 F0' RNG
        (mkst R (zw AddrAU.f_ib_in) M s6a_rom) R' HR Hfr Hms.
      all: try sh_rd. all: try side. all: rest.
      all: try (rewrite Z.add_0_l; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_IN3" G end.
      exists R'. split; [cbn [ibin_mem]; first [exact Hms | match type of Hms with ?T => idtac "HMS3" T end; fail]|].
      split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
      first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFR3" T end; fail].
Qed.

(* ---------------------------------------------------------------------------------------------------------- *)
(** ib_out(ctx = cp, buf = p, len = n): calls++; h := the FNV fold of buf (h loaded from and stored at cp + 40 at
    every trip, each window byte's shadow checked); total += len; stopped := 1 and answer 1 iff total > IB_OUT_MAX.
    Head (+0x0 .. +0x70), one trip of the fold (+0x70 .. +0x70 / the tail), the loop, the tail (+0xd4 .. ret). *)
Definition ibo_loop : Z := (addr! (AddrAU.f_ib_out + 0x70)).
Definition ibo_tail : Z := (addr! (AddrAU.f_ib_out + 0xd4)).
Definition ibo_C : cfg := CFG [] [] [EVar 1%nat] [ibo_loop; ibo_tail] [].

(* the machine stores h * prime unreduced; its 8 bytes are fnv_step's (IbCb6p's) *)
Lemma fnv_le8 : forall h b, Z_to_le_bytes 8 (DslBytes.fnv_step h b) = Z_to_le_bytes 8 (Z.lxor h b * 1099511628211).
Proof.
  intros h b. rewrite <- (SymExec.Z_to_le_bytes_mod 8 (DslBytes.fnv_step h b)), <- (SymExec.Z_to_le_bytes_mod 8 (Z.lxor h b * _)).
  change (8 * Z.of_nat 8) with 64. rewrite DslBytes.fnv_step_spec. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.two64 with (2 ^ 64).
  change DslBytes.fnv_prime with 1099511628211. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma fnv_zw : forall h b, zw (Z.lxor h b * 1099511628211) = zw (DslBytes.fnv_step h b).
Proof.
  intros h b. rewrite DslBytes.fnv_step_spec. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.two64 with (2 ^ 64).
  change DslBytes.fnv_prime with 1099511628211. rewrite <- zw_mod. reflexivity.
Qed.
Lemma fnv_range : forall h b, 0 <= DslBytes.fnv_step h b < 2 ^ 64.
Proof. intros h b. rewrite DslBytes.fnv_step_spec. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.two64 with (2 ^ 64). apply Z.mod_pos_bound. lia. Qed.

(** the head (both): ra to sp - 8, the two UBSan checks of ctx (not null, 8-aligned), the shadow base (a4), calls++
    (at cp + 24), a5 = n << 32 (the tail's addend); n = 0 -> the tail; else a2 = cp + 40, a6 = n, a7 = (p <> 0) = 1,
    t0 = the shadow address of cp + 40, t1 = the FNV prime, t2 = a3 = p, then the loop. h is not read here (on ASan
    the head loads it into a7) *)
Lemma ib_out_head : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp cp p n c : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 < p -> p + n < 2 ^ 59 -> 0 <= n < 2 ^ 31 -> 0 <= c < 2 ^ 62 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 24) 8 c ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M cp 48 ->
  (sp <= cp \/ cp + 48 <= sp - 8) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + 6 <= sp - 8 \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + 6 <= cp \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (forall x : word, sp - 8 <= bv_unsigned x < sp -> M x <> None) ->
  (forall x : word, cp + 24 <= bv_unsigned x < cp + 32 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (cp / 2 ^ 3 + 2147450880) 6 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_out) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if n =? 0 then ibo_tail else ibo_loop))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 8)) (Z_to_le_bytes 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (cp + 24))
                              (Z_to_le_bytes 8 (c + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n * 2 ^ 32)
    /\ (n <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (cp + 40)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (cp + 40))
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_prime)
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [2; 5; 6; 7; 12; 13; 14; 15; 16; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R sp cp p n c H10 H11 H12 H2 Hcp0 Hcpa Hcp1 Hp0 Hpn Hn Hc Hsp Hspa Cc CG CV Zc D1 D2 D3 WS W24 Rsp Rcp Rimg Rcs.
  pose proof (shadow_of_range cp ltac:(lia)) as Rc.
  assert (E24 : (cp + 24) / 2 ^ 3 = cp / 2 ^ 3 + 3) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  assert (E40 : (cp + 40) / 2 ^ 3 = cp / 2 ^ 3 + 5) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  rewrite !shadow_of_div in Rc, D2, D3. rewrite shadow_of_div.
  unfold A_SHGOT, A_SHVAR, SHB in *. unfold ibo_tail, ibo_loop.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - subst n.
    symexF s6a_segs ibo_C 30%nat [false; false; false; true]
      [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (12, ELit 0)]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^59); (35%nat, 2^62)] NoRegions
      [sp; cp; p; c] NoVals F0 F0' RNG
      (mkst R (zw AddrAU.f_ib_out) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (rewrite Z.add_0_l; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_HEAD0" G end.
    exists R'. split; [cbn [Z.eqb]; replace (sp - 8) with (sp + -8) by lia; symex_pc_lit;
                       first [exact Hms | match type of Hms with ?T => idtac "HMSH0" T end; fail]|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A;
            first [reflexivity | match type of A with ?T => idtac "A15H0" T end; fail]|].
    split; [intros []; reflexivity| first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFRH0" T end; fail]].
  - symexF s6a_segs ibo_C 40%nat [false; false; false; false]
      [RVal (ELit AddrAU.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (12, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^59); (35%nat, 2^62); (36%nat, 2^31)] NoRegions
      [sp; cp; p; c; n] NoVals F0 F0' RNG
      (mkst R (zw AddrAU.f_ib_out) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (rewrite Z.add_0_l; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_HEAD1" G end.
    replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0).
    exists R'. split; [replace (sp - 8) with (sp + -8) by lia; symex_pc_lit;
                       first [exact Hms | match type of Hms with ?T => idtac "HMSH1" T end; fail]|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [rewrite (Hfr 10%bv) by reflexivity; exact H10|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (15%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?Z.shiftl_mul_pow2 by lia; rewrite ?Z.mod_small by lia; mlia
                  | match type of A with ?T => idtac "A15H1" T end; fail]|].
    split; [| first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFRH1" T end; fail]].
    intros _. split; [rewrite (Hfr 11%bv) by reflexivity; exact H11|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A;
            first [f_equal; rewrite ?Z.mod_small by lia; mlia | match type of A with ?T => idtac "A16H1" T end; fail]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A;
            first [reflexivity | destruct (Z.ltb_spec 0 p); [reflexivity| lia]
                  | match type of A with ?T => idtac "A17H1" T end; fail]|].
    split; [symex_reg HR (5%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia]|].
    symex_reg HR (6%bv : reg) as A; rewrite A; reflexivity.
Qed.

(** one trip of the fold at +0x70 (both): the three UBSan checks of the cursor (a3 not below a1 = p; `(p <> 0) xor
    (a3 = 0)` not 0; p not null), buf[i]'s shadow (all zero over the window range [Pw, Pw + Lw)), h's shadow (t0),
    b = buf[i] (through t2), h loaded from cp + 40 (on ASan it stays in a7), a3 = t2 = p + i + 1, a6 = n - i - 1,
    (h ^ b) * prime stored at cp + 40; back to +0x70, or the tail when i + 1 = n *)
Lemma ib_out_trip : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (cp p n i h b Pw Lw : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (cp + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (cp + 40)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_prime -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - i) ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 < p -> 0 <= i < n -> n < 2 ^ 31 -> p + n < 2 ^ 59 ->
  0 <= h < 2 ^ 64 -> 0 <= b < 256 -> 0 <= Pw -> 0 < Lw -> Pw + Lw <= 2 ^ 59 -> Pw <= p + i < Pw + Lw ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 40) 8 h ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (p + i) 1 b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M Pw Lw ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Pw Lw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (cp / 2 ^ 3 + 2147450880) 6 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Pw / 2 ^ 3 + 2147450880) ((Pw + Lw - 1) / 2 ^ 3 - Pw / 2 ^ 3 + 1) ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ibo_loop) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if i + 1 =? n then ibo_tail else ibo_loop))
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (cp + 40)) (Z_to_le_bytes 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_step h b))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - (i + 1))
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 13; 16; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R cp p n i h b Pw Lw H10 H11 H13 H7 H12 H14 H5 H17 H6 H16 Hcp0 Hcpa Hcp1 Hp0 Hi Hn31 Hpn Hh Hb HPw HLw HPwL HPi
    Ch Cb Zc Zw W40 Rcp Rw Rcs Rws.
  pose proof (shadow_of_range (cp + 40) ltac:(lia)) as R40.
  rewrite !shadow_of_div in H5, R40. unfold SHB in *. unfold ibo_tail, ibo_loop.
  destruct (Z.eqb_spec (i + 1) n) as [K1|K1].
  - symexF s6a_segs ibo_C 40%nat [false; false; false; false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (13, EAdd (EVar 33%nat) (EVar 35%nat)); (7, EAdd (EVar 33%nat) (EVar 35%nat));
       (12, EVar 37%nat); (14, ELit 2147450880); (5, EVar 38%nat); (17, ELit 1);
       (6, ELit DslBytes.fnv_prime); (16, ESub (EVar 34%nat) (EVar 35%nat))]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^59); (38%nat, 2^60);
       (39%nat, 256)] NoRegions
      [cp; p; n; i; h; cp + 40; (cp + 40) / 2 ^ 3 + 2147450880; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_ib_out + 0x70))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (rewrite ?Z.add_0_l, ?Z.add_0_r; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_TRIP1" G end.
    replace (i + 1 =? n) with true by (symmetry; apply Z.eqb_eq; exact K1).
    exists R'. split; [symex_pc_lit; rewrite fnv_le8; first [exact Hms | match type of Hms with ?T => idtac "HMST1" T end; fail]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|
            first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFRT1" T end; fail]].
  - symexF s6a_segs ibo_C 40%nat [false; false; false; false; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 36%nat)]
      [(10, EVar 32%nat); (11, EVar 33%nat); (13, EAdd (EVar 33%nat) (EVar 35%nat)); (7, EAdd (EVar 33%nat) (EVar 35%nat));
       (12, EVar 37%nat); (14, ELit 2147450880); (5, EVar 38%nat); (17, ELit 1);
       (6, ELit DslBytes.fnv_prime); (16, ESub (EVar 34%nat) (EVar 35%nat))]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^59); (38%nat, 2^60);
       (39%nat, 256)] NoRegions
      [cp; p; n; i; h; cp + 40; (cp + 40) / 2 ^ 3 + 2147450880; b] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_ib_out + 0x70))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (rewrite ?Z.add_0_l, ?Z.add_0_r; eapply ib_cell_read8; [eassumption | lia | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_TRIP2" G end.
    replace (i + 1 =? n) with false by (symmetry; apply Z.eqb_neq; exact K1).
    exists R'. split; [symex_pc_lit; rewrite fnv_le8; first [exact Hms | match type of Hms with ?T => idtac "HMST2" T end; fail]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (7%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; mlia|
            first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFRT2" T end; fail]].
Qed.

Local Lemma agree_out1 : forall (M M' : word -> option byte) a n,
  (forall x : word, ~ (a <= bv_unsigned x < a + n) -> M' x = M x) -> agree_out [(a, n)] M M'.
Proof. intros M M' a n H x Hx. apply H. intros Hin. apply Hx. left. exact Hin. Qed.
Local Lemma disj1 : forall a n b w, (b + w <= a \/ a + n <= b) -> disj_franges [(a, n)] b w.
Proof. intros a n b w Hd x Hx [Hin|[]]. lia. Qed.

(** the fold's loop: k >= 1 trips over buf[i .. n), n = i + k; h at cp + 40 before and after every trip; the shadow
    facts it reads are kept across the h stores *)
Lemma ib_out_loop : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (k : nat) (M : word -> option byte) (R : bvmap 5 word) (cp p n i h Pw Lw : Z) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr),
  (1 <= k)%nat -> i + Z.of_nat k = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (p + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (cp + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (cp + 40)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_prime -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n - i) ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 < p -> 0 <= i -> n < 2 ^ 31 -> p + n < 2 ^ 59 ->
  0 <= h < 2 ^ 64 -> (forall j, 0 <= j < Z.of_nat k -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win (i + j) < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 40) 8 h ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (p + i) 1 1 (Z.of_nat k) (fun j => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win (i + j)) ->
  0 <= Pw -> 0 < Lw -> Pw + Lw <= 2 ^ 59 -> Pw <= p + i -> p + n <= Pw + Lw ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M Pw Lw ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz cp 48) <= cp + 40 \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz Pw Lw) <= cp + 40 \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw) ->
  (forall x : word, cp + 40 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  (p + n <= cp + 40 \/ cp + 48 <= p + i) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Pw Lw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (cp / 2 ^ 3 + 2147450880) 6 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Pw / 2 ^ 3 + 2147450880) ((Pw + Lw - 1) / 2 ^ 3 - Pw / 2 ^ 3 + 1) ->
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ibo_loop) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ibo_tail) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (cp + 40) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_fold h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice_nat win i k))
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 13; 16; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  induction k as [|k IH]; intros M R cp p n i h Pw Lw win Hk Hkn H10 H11 H13 H7 H12 H14 H5 H17 H6 H16
    Hcp0 Hcpa Hcp1 Hp0 Hi0 Hn31 Hpn Hh Hwin Ch Cb HPw HLw HPwL HPi HPn Zc Zw Dc Dw W40 Hdj Rcp Rw Rcs Rws; [lia|].
  assert (Cb0 : cell s6a_segs M (p + i) 1 (arr_get win i)).
  { pose proof (Cb 0 ltac:(lia)) as C. cbv beta in C. rewrite Z.mul_0_r, !Z.add_0_r in C. exact C. }
  pose proof (Hwin 0 ltac:(lia)) as Hb. rewrite Z.add_0_r in Hb.
  destruct (ib_out_trip RNG M R cp p n i h (arr_get win i) Pw Lw H10 H11 H13 H7 H12 H14 H5 H17 H6 H16 Hcp0 Hcpa Hcp1 Hp0
              ltac:(lia) Hn31 Hpn Hh Hb HPw HLw HPwL ltac:(lia) Ch Cb0 Zc Zw W40 Rcp Rw Rcs Rws)
    as (R1 & MS1 & R1_13 & R1_7 & R1_16 & FR1).
  set (M1 := wbytes M (zw (cp + 40)) (Z_to_le_bytes 8 (DslBytes.fnv_step h (arr_get win i)))) in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (apply wbytes_grows).
  assert (O1 : forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M1 x = M x).
  { intros x Hx. subst M1. apply wbytes_inside; rewrite ?length_Z_to_le_bytes; lia. }
  destruct k as [|k'].
  - (* the last trip *)
    replace (i + 1 =? n) with true in MS1 by (symmetry; apply Z.eqb_eq; lia). cbv iota in MS1.
    exists R1, M1. split; [exact MS1|].
    split.
    { cbn [arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left]. subst M1. apply cell_write_same; lia. }
    split; [exact FR1|]. split; [exact G1| exact O1].
  - (* more trips: the IH from p + (i + 1) *)
    replace (i + 1 =? n) with false in MS1 by (symmetry; apply Z.eqb_neq; lia). cbv iota in MS1.
    pose proof (fnv_range h (arr_get win i)) as Hh1.
    assert (A1 : agree_out [(cp + 40, 8)] M M1) by (apply agree_out1; intros x Hx; apply O1; lia).
    destruct (IH M1 R1 cp p n (i + 1) (DslBytes.fnv_step h (arr_get win i)) Pw Lw win ltac:(lia) ltac:(lia)
                ltac:(rewrite (FR1 10%bv) by reflexivity; exact H10) ltac:(rewrite (FR1 11%bv) by reflexivity; exact H11)
                ltac:(rewrite R1_13; f_equal; lia) ltac:(rewrite R1_7; f_equal; lia)
                ltac:(rewrite (FR1 12%bv) by reflexivity; exact H12) ltac:(rewrite (FR1 14%bv) by reflexivity; exact H14)
                ltac:(rewrite (FR1 5%bv) by reflexivity; exact H5) ltac:(rewrite (FR1 17%bv) by reflexivity; exact H17)
                ltac:(rewrite (FR1 6%bv) by reflexivity; exact H6) R1_16
                Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) Hn31 Hpn Hh1
                ltac:(intros j Hj; replace (i + 1 + j) with (i + (j + 1)) by lia; apply Hwin; lia)
                ltac:(subst M1; apply cell_write_same; lia)
                ltac:(intros j Hj; cbv beta;
                      replace (p + (i + 1) + 1 * j) with (p + i + 1 * (j + 1)) by lia;
                      replace (i + 1 + j) with (i + (j + 1)) by lia;
                      subst M1; apply cell_write_other; [apply (Cb (j + 1)); lia| lia| lia| lia|
                        rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia])
                HPw HLw HPwL ltac:(lia) HPn
                (shz0_agree s6a_segs _ M M1 cp 48 A1 ltac:(apply disj1; lia) Zc)
                (shz0_agree s6a_segs _ M M1 Pw Lw A1 ltac:(apply disj1; lia) Zw)
                Dc Dw ltac:(intros x Hx; apply G1, W40, Hx) ltac:(lia) Rcp Rw Rcs Rws)
      as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    split.
    { replace (arr_slice_nat win i (S (S k'))) with (arr_get win i :: arr_slice_nat win (i + 1) (S k')) by reflexivity.
      unfold DslBytes.fnv_fold in *. cbn [fold_left]. exact C2. }
    split; [intros q Hq; rewrite (FR2 q Hq); exact (FR1 q Hq)|].
    split; [intros x Hx; apply G2, G1, Hx|].
    intros x Hx. rewrite (O2 x Hx). apply O1, Hx.
Qed.

(** the tail at +0xd4 (both; the addend is a5 >> 32, the shadow base a4): total += len (at cp + 16, its shadow checked); stop iff the total passes IB_OUT_MAX (`bltu
    total,        `), and then stopped := 1 (at cp + 32, its shadow checked); a0 = stop; ra back from sp - 8, sp += 16,
    ret (IbCb6p's ibo_tail_mem) *)
Definition ibo_tail_mem (M : word -> option byte) (cp t' : Z) : word -> option byte :=
  let M1 := wbytes M (zw (cp + 16)) (Z_to_le_bytes 8 t') in
  if DslZlib.IB_OUT_MAX <? t' then wbytes M1 (zw (cp + 32)) (Z_to_le_bytes 4 1) else M1.

Lemma ib_out_tail : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp cp n t : Z) (ra : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (n * 2 ^ 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 16) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 <= n < 2 ^ 31 -> 0 <= t <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 16 <= sp < 2 ^ 59 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 16) 8 t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - 8) 8 (bv_unsigned ra) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M cp 48 ->
  (sp <= cp \/ cp + 48 <= sp - 8) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + 6 <= cp \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 24 -> M x <> None) ->
  (forall x : word, cp + 32 <= bv_unsigned x < cp + 36 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (cp / 2 ^ 3 + 2147450880) 6 ->
  exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ibo_tail) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ra (ibo_tail_mem M cp (t + n)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX <? t + n then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [2; 10; 11; 12; 13; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
Proof.
  intros RNG M R sp cp n t ra H10 H15 H14 H2 H1 HRA Hcp0 Hcpa Hcp1 Hn Ht Hsp Ct Cra Zc D1 D2 W16 W32 Rsp Rcp Rcs.
  pose proof (shadow_of_range cp ltac:(lia)) as Rc.
  assert (E16 : (cp + 16) / 2 ^ 3 = cp / 2 ^ 3 + 2) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  assert (E32 : (cp + 32) / 2 ^ 3 = cp / 2 ^ 3 + 4) by (rewrite shr3_add_off by exact Hcpa; reflexivity).
  rewrite !shadow_of_div in Rc, D2. unfold SHB in *.
  subst ra. symex_pc_lit. unfold ibo_tail_mem, ibo_tail. unfold DslZlib.IB_OUT_MAX in *.
  destruct (Z.ltb_spec 262144 (t + n)) as [ST|ST].
  - symexF s6a_segs ibo_C 30%nat [false; false; false] [RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 1%nat)]
      [(2, EVar 33%nat); (10, EVar 32%nat); (15, EShl (EVar 35%nat) 32); (14, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; sp - 16; t; n] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_ib_out + 0xd4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (replace (sp - 16 + 8) with (sp - 8) by lia; eapply ib_cell_read8; [exact Cra | apply u64_range | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_TAIL1" G end.
    cbv zeta iota.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMSL1" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
  - symexF s6a_segs ibo_C 30%nat [false; true] [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 1%nat)]
      [(2, EVar 33%nat); (10, EVar 32%nat); (15, EShl (EVar 35%nat) 32); (14, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^59); (34%nat, 262145); (35%nat, 2^31)] NoRegions
      [cp; sp - 16; t; n] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_ib_out + 0xd4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try side. all: rest.
    all: try (replace (sp - 16 + 8) with (sp - 8) by lia; eapply ib_cell_read8; [exact Cra | apply u64_range | reflexivity]).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_TAIL2" G end.
    cbv zeta iota.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMSL2" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
Qed.

Local Lemma disj2 : forall a n a' n' b w, (b + w <= a \/ a + n <= b) -> (b + w <= a' \/ a' + n' <= b) ->
  disj_franges [(a, n); (a', n')] b w.
Proof. intros a n a' n' b w H1 H2 x Hx [Hin|[Hin|[]]]; lia. Qed.

(* the ctx's 48 bytes at an 8-aligned cp have 6 shadow bytes *)
Local Lemma nshz48 : forall cp, cp mod 8 = 0 -> 0 <= cp -> Z.of_nat (nshz cp 48) = 6.
Proof.
  intros cp Hm H0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia.
  replace (cp + 48 - 1) with (cp + 47) by lia.
  rewrite (shr3_add_off cp 47 Hm). change (47 / 8) with 5. rewrite Z2Nat.id by lia. lia.
Qed.

(** ib_out(ctx = cp, buf = p, len = n), buf inside an all-zero-shadow range [Pw, Pw + Lw) (the window): IbCb6p's
    ib_out_run on ASan. ra's slot sp - 8 is written too; sp and ra come back. *)
Lemma ib_out_run : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (sp cp p n Pw Lw : Z) (win : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr)
                          (oc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_outst) (ra : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw p -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  0 < cp -> cp mod 8 = 0 -> cp + 48 < 2 ^ 59 -> 0 < p -> p + n < 2 ^ 59 -> 0 <= n < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total oc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.IB_OUT_MAX -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls oc < 2 ^ 62 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h oc < 2 ^ 64 -> (forall j, 0 <= j < n -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win j < 256) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total oc) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 24) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls oc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_stopped oc) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (cp + 40) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h oc) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M p 1 1 n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get win) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M cp 48 ->
  0 <= Pw -> 0 < Lw -> Pw + Lw <= 2 ^ 59 -> Pw <= p -> p + n <= Pw + Lw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M Pw Lw ->
  (* the run's writes (ra's slot, the ctx's counters) apart from what it reads after them *)
  (sp <= cp \/ cp + 48 <= sp - 8) -> (sp <= p \/ p + n <= sp - 8) -> (p + n <= cp + 16 \/ cp + 48 <= p) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz cp 48) <= sp - 8 \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz cp 48) <= cp \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of cp) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz Pw Lw) <= sp - 8 \/ sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw) ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz Pw Lw) <= cp \/ cp + 48 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of Pw) ->
  (forall x : word, sp - 8 <= bv_unsigned x < sp -> M x <> None) ->
  (forall x : word, cp + 16 <= bv_unsigned x < cp + 48 -> M x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 16) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (cp / 2 ^ 3 + 2147450880) 6 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG Pw Lw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Pw / 2 ^ 3 + 2147450880) ((Pw + Lw - 1) / 2 ^ 3 - Pw / 2 ^ 3 + 1) ->
  let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out oc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_slice win 0 n) in
  exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_ib_out) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' ra M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if snd r then 1 else 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [2; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (cp + 16) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_total (fst r)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (cp + 24) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_calls (fst r))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (cp + 32) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_stopped (fst r)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (cp + 40) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ibo_h (fst r))
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (sp - 8 <= bv_unsigned x < sp) -> ~ (cp + 16 <= bv_unsigned x < cp + 36) ->
          ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M' x = M x).
Proof.
  intros RNG M R sp cp p n Pw Lw win oc ra H10 H11 H12 H1 HRA H2 Hcp0 Hcpa Hcp1 Hp0 Hpn Hn Hsp Hspa Hto Hca Hh Hwin
    Ct Cc Cs Ch Cb CG CV Zc HPw HLw HPwL HPp HPn Zw D1 D2 D3 D4 D5 D6 D7 WS W Rsp Rcp Rimg Rcs Rw Rws r.
  set (t := ZArmsGen.ibo_total oc) in *. set (c := ZArmsGen.ibo_calls oc) in *.
  set (s := ZArmsGen.ibo_stopped oc) in *. set (h := ZArmsGen.ibo_h oc) in *.
  assert (LEN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n) = n).
  { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (arr_slice win 0 n)) with (zlength (arr_slice win 0 n)).
    rewrite arr_slice_length. lia. }
  rewrite (nshz48 cp Hcpa ltac:(lia)) in D4, D5.
  destruct (ib_out_head RNG M R sp cp p n c H10 H11 H12 H2 Hcp0 Hcpa Hcp1 Hp0 Hpn Hn ltac:(lia) Hsp Hspa Cc CG CV Zc
              D1 D4 D5 WS ltac:(intros x Hx; apply W; lia) Rsp Rcp Rimg Rcs)
    as (R1 & MS1 & R1_2 & R1_10 & R1_14 & R1_15 & R1_N & FR1).
  rewrite H1 in MS1.
  set (M1 := wbytes (wbytes M (zw (sp - 8)) (Z_to_le_bytes 8 (bv_unsigned ra))) (zw (cp + 24)) (Z_to_le_bytes 8 (c + 1)))
    in *.
  assert (G1 : forall x : word, M x <> None -> M1 x <> None) by (intros x Hx; apply wbytes_grows, wbytes_grows, Hx).
  assert (O1 : forall x : word, ~ (sp - 8 <= bv_unsigned x < sp) -> ~ (cp + 24 <= bv_unsigned x < cp + 32) -> M1 x = M x).
  { intros x Hx1 Hx2. subst M1. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity. }
  assert (A1 : agree_out [(sp - 8, 8); (cp + 24, 8)] M M1).
  { intros x Hx. apply O1; intros Hin; apply Hx; cbn [in_franges]; lia. }
  assert (Cc1 : cell s6a_segs M1 (cp + 24) 8 (c + 1)) by (subst M1; apply cell_write_same; lia).
  assert (Ct1 : cell s6a_segs M1 (cp + 16) 8 t)
    by (apply (cell_agree_out _ _ _ _ _ _ _ A1); [apply disj2; lia| lia| lia| exact Ct]).
  assert (Ch1 : cell s6a_segs M1 (cp + 40) 8 h)
    by (apply (cell_agree_out _ _ _ _ _ _ _ A1); [apply disj2; lia| lia| lia| exact Ch]).
  assert (Cs1 : cell s6a_segs M1 (cp + 32) 4 s)
    by (apply (cell_agree_out _ _ _ _ _ _ _ A1); [apply disj2; lia| lia| lia| exact Cs]).
  assert (Cra1 : cell s6a_segs M1 (sp - 8) 8 (bv_unsigned ra)).
  { subst M1. apply cell_write_other; [apply cell_write_same; lia| lia| lia| lia| rewrite length_Z_to_le_bytes; lia|
                                        rewrite length_Z_to_le_bytes; lia]. }
  assert (Zc1 : shz0 s6a_segs M1 cp 48)
    by (apply (shz0_agree s6a_segs _ M M1 cp 48 A1); [rewrite (nshz48 cp Hcpa ltac:(lia)); apply disj2; lia | exact Zc]).
  assert (Zw1 : shz0 s6a_segs M1 Pw Lw) by (apply (shz0_agree s6a_segs _ M M1 Pw Lw A1); [apply disj2; lia | exact Zw]).
  (* the fold: M2 at the tail's entry, with the folded h at cp + 40 *)
  assert (FOLD : exists R2 M2, mstepsF s6a_segs RNG (mkst R1 (zw (if n =? 0 then ibo_tail else ibo_loop)) M1 s6a_rom)
                                 (mkst R2 (zw ibo_tail) M2 s6a_rom)
                   /\ cell s6a_segs M2 (cp + 40) 8 (DslBytes.fnv_fold h (arr_slice win 0 n))
                   /\ (forall q, reg_in q [7; 13; 16; 28; 29]%bv = false -> getr R2 q = getr R1 q)
                   /\ (forall x : word, M1 x <> None -> M2 x <> None)
                   /\ (forall x : word, ~ (cp + 40 <= bv_unsigned x < cp + 48) -> M2 x = M1 x)).
  { destruct (Z.eqb_spec n 0) as [N0|N0].
    - exists R1, M1. split; [apply mstepsF_refl|].
      split.
      { subst n. unfold arr_slice. cbn [Z.to_nat arr_slice_nat]. unfold DslBytes.fnv_fold. cbn [fold_left]. exact Ch1. }
      split; [intros; reflexivity|]. split; [intros x Hx; exact Hx| intros; reflexivity].
    - destruct (R1_N N0) as (R1_11 & R1_13 & R1_7 & R1_12 & R1_16 & R1_17 & R1_5 & R1_6).
      destruct (ib_out_loop RNG (Z.to_nat n) M1 R1 cp p n 0 h Pw Lw win ltac:(lia) ltac:(lia) R1_10
                  R1_11 ltac:(rewrite R1_13; f_equal; lia) ltac:(rewrite R1_7; f_equal; lia) R1_12 R1_14 R1_5 R1_17 R1_6
                  ltac:(rewrite R1_16; f_equal; lia)
                  Hcp0 Hcpa Hcp1 Hp0 ltac:(lia) ltac:(lia) Hpn Hh
                  ltac:(intros j Hj; rewrite Z.add_0_l; apply Hwin; lia)
                  Ch1
                  ltac:(intros j Hj; cbv beta; rewrite Z.add_0_r, Z.add_0_l;
                        apply (cell_agree_out _ _ _ _ _ _ _ A1); [apply disj2; lia| lia| lia| apply Cb; lia])
                  HPw HLw HPwL ltac:(lia) HPn Zc1 Zw1
                  ltac:(rewrite (nshz48 cp Hcpa ltac:(lia)); lia) ltac:(lia)
                  ltac:(intros x Hx; apply G1, W; lia) ltac:(lia) Rcp Rw Rcs Rws)
        as (R2 & M2 & MS2 & C2 & FR2 & G2 & O2).
      exists R2, M2. split; [exact MS2|]. split; [exact C2|]. split; [exact FR2|]. split; [exact G2| exact O2]. }
  destruct FOLD as (R2 & M2 & MS2 & Ch2 & FR2 & G2 & O2).
  assert (A2 : agree_out [(cp + 40, 8)] M1 M2) by (apply agree_out1; intros x Hx; apply O2; lia).
  destruct (ib_out_tail RNG M2 R2 sp cp n t ra
              ltac:(rewrite (FR2 10%bv) by reflexivity; exact R1_10) ltac:(rewrite (FR2 15%bv) by reflexivity; exact R1_15)
              ltac:(rewrite (FR2 14%bv) by reflexivity; exact R1_14) ltac:(rewrite (FR2 2%bv) by reflexivity; exact R1_2)
              ltac:(rewrite (FR2 1%bv), (FR1 1%bv) by reflexivity; exact H1) HRA Hcp0 Hcpa Hcp1 Hn Hto Hsp
              ltac:(apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Ct1])
              ltac:(apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Cra1])
              (shz0_agree s6a_segs _ M1 M2 cp 48 A2 ltac:(rewrite (nshz48 cp Hcpa ltac:(lia)); apply disj1; lia) Zc1)
              D1 D5
              ltac:(intros x Hx; apply G2, G1, W; lia) ltac:(intros x Hx; apply G2, G1, W; lia) Rsp Rcp Rcs)
    as (R3 & MS3 & R3_10 & R3_2 & FR3).
  set (M3 := ibo_tail_mem M2 cp (t + n)) in *.
  assert (Cc2 : cell s6a_segs M2 (cp + 24) 8 (c + 1))
    by (apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Cc1]).
  assert (Cs2 : cell s6a_segs M2 (cp + 32) 4 s)
    by (apply (cell_agree_out _ _ _ _ _ _ _ A2); [apply disj1; lia| lia| lia| exact Cs1]).
  assert (O3 : forall x : word, ~ (cp + 16 <= bv_unsigned x < cp + 24) -> ~ (cp + 32 <= bv_unsigned x < cp + 36) -> M3 x = M2 x).
  { intros x Hx1 Hx2. subst M3. unfold ibo_tail_mem.
    destruct (DslZlib.IB_OUT_MAX <? t + n);
      rewrite ?wbytes_inside by (rewrite ?length_Z_to_le_bytes; lia); reflexivity. }
  assert (A3 : agree_out [(cp + 16, 8); (cp + 32, 4)] M2 M3).
  { intros x Hx. apply O3; intros Hin; apply Hx; cbn [in_franges]; lia. }
  exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
  unfold r, ZArmsGen.ib_out. rewrite LEN. fold t c s h.
  subst M3. unfold ibo_tail_mem in *. unfold DslZlib.IB_OUT_MAX in *.
  destruct (Z.ltb_spec 262144 (t + n)) as [ST|ST];
    cbv iota zeta in A3, O3, R3_10 |- *;
    cbn [fst snd ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h].
  - split; [exact R3_10|]. split; [exact R3_2|].
    split.
    { intros q Hq. rewrite (FR3 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split.
    { apply cell_write_other; [apply cell_write_same; lia| lia| lia| lia| rewrite length_Z_to_le_bytes; lia|
                                         rewrite length_Z_to_le_bytes; lia]. }
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply disj2; lia| lia| lia| exact Cc2]|].
    split; [apply cell_write_same; lia|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply disj2; lia| lia| lia| exact Ch2]|].
    split; [intros x Hx; apply wbytes_grows, wbytes_grows, G2, G1, Hx|].
    intros x Hx1 Hx2 Hx3. rewrite (O3 x) by lia. rewrite (O2 x) by lia. apply O1; lia.
  - split; [exact R3_10|]. split; [exact R3_2|].
    split.
    { intros q Hq. rewrite (FR3 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      rewrite (FR2 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split; [apply cell_write_same; lia|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply disj2; lia| lia| lia| exact Cc2]|].
    split; [apply cell_write_other; [exact Cs2| lia| lia| lia| rewrite length_Z_to_le_bytes; lia| rewrite length_Z_to_le_bytes; lia]|].
    split; [apply (cell_agree_out _ _ _ _ _ _ _ A3); [apply disj2; lia| lia| lia| exact Ch2]|].
    split; [intros x Hx; apply wbytes_grows, G2, G1, Hx|].
    intros x Hx1 Hx2 Hx3. rewrite (O3 x) by lia. rewrite (O2 x) by lia. apply O1; lia.
Qed.
End FXG.
