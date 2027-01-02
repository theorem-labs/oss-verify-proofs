(*                      (                       , helper of owner          ;                                   ):
   D17b/DUAU/Tr2/AsanW/F_alarge.v =               of                           (TOOLS 2646537a; its output is byte-identical
   to r10's, r12's and r13's) of the DUA r2 text
   D17b/DUA/Tr2/AsanW/F_alarge.v md5                                  (replay 0); names and statements kept; AU r2 pin 82286177.
   - SOURCE = the DUA F_alarge EDITION 2 (           's speed edition,                   row 41;       
                   stage md5 = this md5, so it is the PLACED DUA text once      swaps); on AU, ed.1         's
     poison_shadow call_sp_clr sentence took 3.23 s u (load 85), over      
   - REVIEW-SIZE (STOP-CHECK): `AddrAU.img_hi * k <= a` with 0 <= k <= 1 is an ADDRESS bound (iclr_int: the client
     range lies below img_lo or at / above img_hi), not a size: kept.
   - REVIEW-HEX: runtime layout VALUES, not image addresses (the allocator magic 0xCC6E96B9CC6E96B9, the shadow
     offset 0x7fff8000, the shadow / high-memory bounds 0x10007fff8000, 0x7fffffffffff, 0x2008fff7000, as in the
     placed DUA text): kept.
   - REVIEW-GOTREL: each `AddrAU.sec_got_lo + off` cell read on the AU ELF (                ): sec_got_lo = the AU
     .got start, and the AU .got holds the same word at the same offset (+0x40 PageSizeCached, +0x48
     SecondaryAllocatorName, +0x50 .. +0x78 common_flags_dont_use, asan_flags_dont_use_directly,
     __asan_shadow_memory_dynamic_address, kMidMemBeg, kMidMemEnd, kHighMemEnd, +0x80 real_memset, +0xcb8 the value
     0x10): kept.
   - REVIEW-DEC (r12): every decimal the scan flags is a SIZE or COUNT that only lies inside the image range by its
     value (1048576, 131072, 65536; 65537 = the primary size-class limit + 1 in needed_size bounds;       = the
     secondary map size floor): kept, as in the placed DUA text.
   - REVIEW-SECREL (r14, STOP-CHECK x2; found first by my image-word sweep,                  over every AddrAU.d_
     name of my 19 texts): SecondaryAllocatorName's image word is .rodata + 0x92ad on AU ("LargeMmapAllocator"),
     .rodata + 0x9193 on ASan: `AddrAU.sec_rodata_lo + 0x9193` -> `AddrAU.sec_rodata_lo + 0x92ad` (x2; sec_rodata_lo
     = the AU .rodata start,                 ), the spelling of the placed AU            (the string has no symbol
     of its own). Every other d_ word these texts name is BSS (runtime state) or the same symbol on both pins
     (real_memcpy -> f_memcpy, real_memset -> f_memset).
   - REVIEW-ASANSHAD (r13, STOP-CHECK; also           's AU-shadow range and          's                    ): the
     decimal            in a premise `.. <= shad a` is the SHADOW of the ASan pin's img_hi (img_hi / 8 + 0x7fff8000;
     the AU value is           ): `          ` -> `(addr! (AddrAU.img_hi / 8 + 0x7fff8000))`, the spelling
     F_alarge's own ablk_shad_int already uses (x1). Symbol + offset only. THE ASan r2 HEADER FOLLOWS. *)
(*                               (                     ,           's W8-mallocS bundle,                           ; api r2 ASan):
   D17b/DUA/Tr2/AsanW/F_alarge.v =           's               +              of the 11-15         D17b/AsanW/F_alarge.v (replay 0),
   names and statements kept (relabelled). r2 fixes (tools in                              ):
   - data-address sums wrapped in addr! (               the steppers match cell addresses as literals);
   - image words relabel left unmapped named by symbol + offset (          +                       .got slots as AddrAU.sec_got_lo + offset, the r2 .got being the 11-15 .got moved as a block; TLS and .rodata words);
   - pc-sum patterns bound as ?pcq and compared by constr_eq with the vm_compute value (           );
   - rng_aimg patterns written as rng _ AddrAU.img_lo _ (             );
   - decimal image addresses and 11-15 image bounds named (             + asan/w8/decimals-W8*.tsv);
   - speed (      ): the large_cells transports in three sentences; amo_stepA and step per goal; two calls by call_sp_box (edition 2: the callee's target region cleared and the caller's other memory facts boxed in the continuation before post_call, then carried over a          in their own sentences); the last popcount shift by step + unsigned_lit_wrap instead of zstep; large_spec's Qed split: its proof from the K5 test on is the new lemma large_spec_tail over the context printed there (                       ; addresses written back as symbol + offset);
   EDITION 2 (                             , SUPERSEDES         ;           's             follow-up on the two ENGINE
   SLOW rows): proof-only, every statement unchanged; the two poison_shadow calls by call_sp_box + carries (above).
   Symbol plus offset only. *)
(* reloc14 552460ff8d689ad57aa8fcfef0d3bab8 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import MM_syscalls StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ASecSlog. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RT_stubs. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_memset. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_apoison0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_aalloc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_acache3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_ammap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_ammapz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_alarge () := KReplay.lz_vm "##T%I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Frame3ivlC=!smZ4D17b4DUAU3Tr25AsanW8F_alarge7CANSEC2;!s4$_cells!u#f5munch!sogwmonoC<!urn4AImg5asegsC56Stdlib6ZArith6BinInt1Z2le!tBp5ABase7AIMG_HI!yH,5Lists7ListDef6Forall!yi?prod!sF45Logic2or!s@:3and00C!s{;3snd!ud|LO!tF=fst!wH<3add!~B>Z!}uI1!uNp7F_ammap:rmap!|:&!t-o9F_apoison<!s,%!}Ff4Step8rw!sq%K!#4Z@2I!}h`Cells4cell00K!spk1C!#8[?7Z_to_bv!uPB1!t^l4!spl2!{F@1!}Iv5ATP88!t#v4ATSD!#4D8eq!#4%=8list_ind!#8ye=disjoint_fromK!t[74True01K!#6]@1C!sb76eq_indI!s~=!#6{85False!uz4!sC%9!sC$!uw$!sE77f_equal!sC88!t_%_r!ua83and01I4!#6]%9micromega:ZM!s1';!#6r$!w5$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!wZ<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol!y^/!}v63!se66VarMap1t!sDB2!sD@!xD7!sD,!x675Tauto8GFormula08I!uzC7!sQ'0C!su;5eK!{v5!|Z-uni!t\?4kind!wT8!t|36!sJF5!sJF4K!ulL1!xj>5PExpr!{jF3Op2!xW8!sp2!#4>=!vb$!t[F3!si<!#Km&!t}J1!x]<8B!v;&!sH6!|z-CZ!sT$Checker_sound!#4O72eq01!yT=bool!#OL-!sF81!tZA=!tZ0!sR6!|D&4f!#9xhB!#BE&_transpor!#F^<6of_nat!zuF3C!#?Wd:!te%size".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
(* [comment removed for export] *)
Local Ltac eass_fast :=
  first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end
        | lazymatch goal with
          | |- rw_cells _ ?m ?a _ => match goal with H : rw_cells _ m a _ |- _ => exact H end
          | |- bytes_at _ ?m ?a _ => match goal with H : bytes_at _ m a _ |- _ => exact H end
          | |- u64arr _ ?m ?a _ => match goal with H : u64arr _ m a _ |- _ => exact H end
          | |- u32arr _ ?m ?a _ => match goal with H : u32arr _ m a _ |- _ => exact H end
          | |- stk _ ?m _ _ => match goal with H : stk _ m _ _ |- _ => exact H end
          | |- mem_inv _ ?m => match goal with H : mem_inv _ m |- _ => exact H end
          end
        | eassumption ].
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac mem_after_store ::= mem_after_store_fast.
(* [comment removed for export] *)
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.   (* [comment removed for export] *)
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
(* [comment removed for export] *)
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.

Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
(* [comment removed for export] *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
Definition large_entry := AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm.
End CANSEC1.
Notation LARGE_STACK := 496 (only parsing).   (* [comment removed for export] *)   (* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAU.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrAU.img_lo + k * 18446744073709551616 /\ AddrAU.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
(* [comment removed for export] *)
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Definition large_cells (ctx t PA : Z) (m : amem) : Prop :=
     rmap_cells m /\ poison_cells m
  /\ rw_cells asegs m (addr! (AddrAU.sec_got_lo + 0x48)) [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE)] /\ rw_cells asegs m AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE [C8 (Z_to_bv 64 (addr! (AddrAU.sec_rodata_lo + 0x92ad)))]
  /\ rw_cells asegs m AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)]
  /\ rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)]
  /\ rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)].      (* [comment removed for export] *)

Lemma large_cells_frame : forall ctx t PA m m' W, large_cells ctx t PA m -> munch W m m' -> wmono asegs m m' ->
  AIMG_HI <= ctx ->
  Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv))      (* [comment removed for export] *)
                    \/ ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x58)) <= fst iv /\ snd iv <= (addr! (AddrAU.d__ZL11ioctl_table + 0x1908)))) W -> large_cells ctx t PA m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_alarge ()) [] "#'3/p%1p%2p%3p%4p%5p%6p'2g0000S10Q!s%$g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17!s7%8O1S19O1g002YQ11Q12Q!sG%:O1O1pB1!tB$;Q1;g003;S1<g003[S1=!s[$4bS1>f5f4f3f2O4g006Lf1!s3$3g007Ug008^S1?f4f3!s9$:6S1@g00:RS1Af8O2g00;mS1Bg00<NS1C!uU%O2S1DQ1Dg00<nS1Eg00=HS1FQ1EQ!sf$=cS1G!sR%f0O3S1Hg00>@O2Q1@Q1Ag00?[S1I!sH/JO2O2!sg%Q!sU$@8S1Kf:g00@US1L!vS/A3S1MQ1MQ15O1!s$,S1NO2S1O!t5&Kf:Q!s^-!s%'M!s+$!w:&P!sf1QO2Q!tX%O2Q1F!sm$L!se4M!sq1M!s>-!s82!t4&RO1S1SO1S1T!t>/!tD'U!s73V!tS$!v$%!u97!tI>!s5%S!sn%WO1S1X!tA5!t:/YO2O2S1ZO2i202ivpB0120f4O3Q1Fg00AXS1[f7O1!s5%C8S1\!s5,D\S1]Q1?f7!tv1M!s%13!s%7!v&$S1^!tZ,_!tg/`!s3/ag00EgS1bg00FGS1cg00GQS1dg00H[S1eQ19!tP7!t\8MQ!tC,O1S1fO1!s$3S1gO2!|S$IAS1hQ1cO1O3S1iO4!y-$!uj'gQ1bQ1cQ1dQ!tR,M!tO4!s5/!s+/!y/$j!t?%k!tT5!s$&2O1Q!tR-l!tR2!{I;M!tR7!y%$mO1S1n!t2/S1o!s/'p!s:,q!uT%g00IaS1r!uY$!|b%4!te5s!te;MQ!sz/t!sz+Jk!vR%g00L5S1uO2S1v!sz1w!sz0g00LSS1x!w:2g00MlS1y!t_3z!t_2y!s^2f:!sX1!sU2O!sU39!sU5!{a=3Q!~55{!yC73!s%48!s\1|!w1%S1}!t_38!s>%~!s>'~!tk-3O3O4!#4w$!s$,Q1>f;f:f9f7O4f4Q1[f9!~$$!u@&!#6-4!};/20!u6F!~T2!}9/!s+/!#6v%S2!vA0!s$7S22!xG22!wp0:Q22!tf'}!sL/4!sL1!w29!tk+!#4%%S25!tM36!ul@!~J5!}&4!uZ1S27O1S2!xS0!s$&!u]$!t:A!t7>!#86?!t&\MQ!#3/0!s$1S29!t$G3!tx1!t1/m!sy5:O1S2;!s:-!t0C!w+%:!sn0!sZE!t1/S2<!~;2!s$+S2=!y_;!vC/!s/'27!tU0!t-+>!t\'!#6D'u!{=3?!#3X':!wb:!s%$!yQ'S2@!t11A!ug-vO1S2B!t+/C!~m'!uB$\f;!~W/;Q1aQ!#:{0;Q1gQ!#9b0;Q1qQ!#860;Q1tQ!#7M0;Q1xQ!#6{0;!#6{5>!#6{<;Q1Kf>Q1NO2!s\3=!#7&9;Q!#6\+!#5~3!xJ$S2D!s>&2D!#5~F?f>f=f;O4!#H5$f0!t8&<Q20Q!#410=Q22Q!#3v0=Q26Q!yP1=Q2>Q!xS-=Q2AQ!w]2!s?$>!su5>!su5>!su2>!su/!xR&?!xR/?!xR5?!xR5?!xR5?!xR5?!xR5?!xR6B!xR=?Q1KfB!xR8A!xR:?!xR?@!xR%E!xR'E!xRGCfBfAf?!xR4@!wH5A!wH5A!wH2A!wH4!s=$B!s`5B!s`2B!s`,!x$&C!x$/C!x$5C!x$5C!x$5C!x$5C!x$5C!x$6F!x$=CQ1KfF!x$8E!x$:C!x$?D!x$%F!x$'F!x$GGfFfEfC!x$4D!w35E!w32E!w32!s;$F!sK2F!sK'!wV&G!wV/G!wV5G!wV5G!wV5G!wV5G!wV5G!wV6J!wV=GQ1KfJ!wV8I!wV:G!wV?H!wV%G!wV'G!wVGKfJfIfG!wV4H!vv2I!vv2J!vv/J!vv5J!vv5J!vv5J!vv5J!vv5J!vv6M!#<s2H!sX2KfM!vy8L!vD%I!sb/J!u]+J!w#?K!sa%K!w#'K!w#E!vJ$K!vJ/K!vJ5K!vJ5K!vJ5K!vJ5K!vJ5K!vJ6N!zB=KQ1KfN!vG%!va%!s='!u}42IQ2J!u^7Q1>fOfNfMfKO4f0Q1\fM!uh/N!~95N!#D651MQ!#I:4L!uB2!#L$<3Q!#Ue$S2M!sk1!y?3N!tW>!sq'!sj3S2O!tW@!#Co-!#GZ1!s2%!#Uz%S2P!tk2!s$,!#Fw?M!t2:MQ!sxC!z`,S2Q!uq129!v|F!s%AM!s%O4!tx<!s$$S2R!sGA!x:5S!uG2<!uG7M!s%~!u%F!s$@S2T!xi02BQ2C!ws%U!zf;!tM+3Q!#[C&!su,V!#3<%!|u:3Q!#KC2W!vQi2!#dO5!s$6!x-2X!#3R-!ud,O!#5z4O!#5z4O!#5z4O!#5z4O!#5z4O!#5z5R!#5z<OQ1KfR!#9C7Q!#=>9O!#9=>P!#9=$Y!xa'Y!#9=@Q1>fSfRfQfO!#=<3P!#6Y4QQ2LQ!#5;0QQ2OQ!~[1QQ29Q!|M1QQ2<Q!z41QQ!yf1QQ2WQ!w{;R!tG5R!tG5R!tG5R!tG5R!tG2R!tG3!sQ,S!yB5S!yB5S!yB5S!yB5S!yB5S!yB6V!yB=SQ1KfV!yB8U!yB:S!yB?T!yB%Z!yB'Z!yBEWfVfUfS!yB4T!wf5U!wf5U!wf5U!wf5U!wf2U!wf=V!t25V!t25V!t25V!t22V!t21!sO,W!xp5W!xp5W!xp5W!xp5W!xp5W!xp6Z!xp=WQ1KfZ!xp8Y!xp:W!xp?X!xp%[!xp'[!xpE[fZfYfW!xp4X!wQ5Y!wQ5Y!wQ5Y!wQ2Y!wQ;Z!su5Z!su5Z!su2Z!su/!sM,[!xF5[!xF5[!xF5[!xF5[!xF5[!xF6^!xF=[Q1Kf^!xF8]!xF:[!xF?\!xF%\!xF'\!xFE_f^f]f[!xF4\!w<5]!w<5]!w<2]!w<9^!s`5^!s`2^!s`,!sK,_!wt5_!wt5_!wt5_!wt5_!wt5_!wt6b!wt=_Q1Kfb!wt8a!wt:_!wt?`!wt%]!wt']!wtEcfbfaf_!wt4`!w#5a!w#2a!w#7b!sK2b!sK'!sI,c!wJ5c!wJ5c!wJ5c!wJ5c!wJ5c!wJ6f!wJ=cQ1Kff!wJ8e!wJ:c!wJ?d!wJ%^!wJ'^!wJEgfffefc!wJ4d!vj2e!vj5f!vj5f!vj5f!vj5f!vj5f!vj5f!vj6i!v41S2_!sX2Kfi!vm8h!v8%`!sb/a!uS+f!vs?g!sa%b!vs'b!vsC!t]'g!v>5g!v>5g!v>5g!v>5g!v>5g!v>6j!z&=gQ1Kfj!#Wn%_!uq+g!#Wn6`Q2a!uR5Q1>fkfjfifg!#Wl$!sg$i!u\5j!u\5j!u\5j!u\5j!u\5j!u\6m!xt3c!sX2Kfm!xt8l!x9%d!sb/e!v%+j!xt?k!sa%f!vA'f!xt?!t[,k!v%5k!v%5k!v%5k!v%5k!v%6n!x_=kQ1Kfn!x_&c!u\+k!x_7dQ2e!u=3Q1>fofnfmfk!x]-m!uG5n!uG5n!uG5n!uG5n!uG6q!xJ3g!sX2Kfq!xJ8p!wg%h!sb/i!ul+n!xJ?o!sa%j!v+'j!xJ=!tY,o!ul5o!ul5o!ul5o!ul6r!x5=oQ1Kfr!x5&g!uG+o!x57hQ2i!u$1Q1>fsfrfqfo!x3-q!u25r!u25r!u25r!u26!#~'3k!sX2Kfu!wx8t!w=%l!sb/m!uW+r!wx?s!sa%n!uo'n!wx;!tW,s!uW5s!uW5s!uW6v!wc=sQ1Kfv!wc&k!u2+s!wc7lQ2m!tk/Q1>fwfvfufs!wa-u!tu5v!tu5v!tu6!$8322o!sX2Kfy!wN8x!vk%p!sb/q!uB+v!wN?w!sa%r!uZ'r!wN9!tU,w!uB5w!uB6z!w9=wQ1Kfz!w9&o!tu+w!w97pQ2q!tV,Q1>f{fzfyfw!w7-y!t`5z!t`6}!v|3s!sX2Kf}!v|8|!vA%t!sb/u!u,+z!v|?{!sa%v!uE'v!v|7!tS,{!u,6~!vg={Q1Kf~!vg&!#Co+{!vg7tQ2u!tA'Q1>p+01@f~f}f{!vh-}!tN5p+01A!u<%w!uw/x!tW/~Q1Kp+01!$%i%!sC%!s@'!v<<!tR$!t%%!tD'2y!v?5!t5+!sV$!t8&C!wp7!tQ$O!#HD7!sb&!v65wQ2x!t8%!v4&D!t,$!sq$!to%!v=+!uX&!tN$E!tN;!#~o%z!vJ/{!tT/!$#U62zQ2{!tT'!$Sl$@Q1uf0O2S2|Q1E!uz$!$Nm4|!#hD+S2}f!yb$@Q1Kf2f1O2S2~Q1V!yx%!sh+Y!sL'2~!#opK!#iv$!#k\1jO1S30!tM+3!#j+:!sG+!#3N&g00ODS33Q10f2!vm&!#~`$O3Q!s=%1!ti$6O1S34O3!#40$S35g00O^Q1=Q1<Q1=O1Q1BQ1D!s%$!uV%!$Sf%Q2}!uZ%3!$RO&S36!sD,!tA%!#|$$!vP'!s8&!$S%0ZO2!$P?%0O3g00P@S37f1f5f4O3i212HWpB1121i221W!sQ$2!tb3!tG5L!tG4L!tG<!y\$=O1!tM$QQS38Q37!s;'!$X#$e!sP$1!v5$!$Wh%!v>;!tZ5O!tZ4O!u{@Q!uv$7f6O3!up%!t1EP!t14P!ue>bQ1=!z|$3!t;$!s7&3f2O3f8f7!tE'!#RI$i231l!s7$3f0!uqSR!tf4R!uqF:f9!uqMS!t14S!uqBg00QmS39!$\&%3f2O4!v'&!t<DT!t<4T!t<=33!vH$DO1S3:f!#w@$=Q!tG+6f5O4f4O3S3;O3!|j-Kf>f=O2f7!t6$f6f>!t$$37f5!s@$3O2S3<!#W0'33Q3:!zn$!t8$=!t634f3O4f2O3S3>!~\%3:Q!sM55f4O!{S$S3?!{q$RM!sO&3:!u>%p-0f0g00Rig00SES3@n1011230002!s%$!s#$i241!|?%4Q38Q3;f0O6Q3@g00SbQ3<f0O2i252H0pB2125i261H!sV$6f0O1!s0%Q1D!tF$!#3z-!$aF&1O3S3A!#4//I!sA/BO2O2S3C!s^&3A!wq&Y!x'4Y!x'%!sX%O2!#7f&V!s8$!sb'!$]v$3DO!#3~E[!t14[!{W=1!wT+1bQ1D!}8%!w]3<f;O4f:!}b%!sS-!wq$!sS3=f<O4f;O!$eb$TAS3E!x2$:!x2+Q3:f0f5f0i271p!x-2127123!x%&!t5%5!$`V$!t51>f=O4f<O3!xH%3Q3:f!s6$Q!t>%!x&&!t>$1Df0f7f1!t9E6f5!t95?f>O4S3Ff=O3f1!t<%1Df6Q3F!#:h%Df7!sU,@f?O4O3!{|%1Df8!sA,Af@O4!v6%^S3G!ts$!sB'BfAO4!s8$!uB$9fAO3S3H!xU'!y`4c!xU$S3I!xX/c!xX$S3J!yf,!yKIe!yK4e!yK<S3Kf!#342MfLO2fF!#34$EfM!zn%LQ37fD!sC$3S3MO2S3NpB1125!s+$6!#3F$!s|$7!un&8f@!vZ%HQ3GQ3:fB!}:;!vY,EfDO4S3OO3S3P!}J7Q!sB%Q!u?%!vf%P!u^&d!up4d!}H&Q!}H4Q!t$&P!}H&!vxGf!t-4f!}EA!vu/NfMO2fG!vu%Ff!so%37fE!s@$3O2!vl10123!vJBDfCO4S3RO3S3S!vJ9!sB$T!vJ/SQ!y}'3JQ!sA%!v60T!sC&S!v633KfC!{V$U<S3UQ3LQ3M!t5&!s%,bg00UWS3Vg00VCS3Wg00VoS3X!$t2$WXS3Y!s1%XAS3ZQ!s%1g00X`S3[!#ES$\O1S3]O1S3^O1S3_O1S3`O2S3aQ!sv$Q!sq$Q3^O2S3b!s4'[O2S3cO3S3d!t|$Y?S3eO2S3fQ1bQ3VQ3W!se'!sn&g00Yk!s-%ZT!s-%[5!$gx%Q3bO3S3g!t@1\O2S3hQ3cO3O3S3iO3Q!t2%j!t24!sW%_O2S3k!s:1]O2S3l!s:'h!s='ZQ!uv$2S3!#W^$!t%'n!u5;Q3lQ3mO3S3o!sS+p!sS4!tK+g!u,&!sP$!sM'p!s/4!s_/i!sT2!sB/d!sB2n!tH=bQ3o!tH=!we+j!s8-hQ3V!#Pf'!s$:Q1<!sL$g00[SS3q!t:$q!x6%\1S3rQ10f4O2f2g00\OS3sQ10O1O4f1!sN%Q!sI%5O2f3Q!sD+O4g00\mS3t!s7$g00]KS3ug00]oS3v!s;'^ZS3wg00_9S3xQ3xg00_YS3yg00`9S3zQ!sQ&Q3wQ!sG$Q!sB%]S3{!sB7Q!sY<aAS3|!sB;eS3}!ui%bPS3~Q10Q15O2S40g00c3S41g00cZS42Q10Q2}O2S43!uY$d=S44O7Q!t&9Q!s}$Q!s]%32O2S45Q41Q!t1&!$A3%2S46O4Q44O7O7!u8:!t/B0Q!tq$d]S47!t:$!t/%PO2S48!tN&1NO2S49O3S4:!t=&!s|B!sq$!sf,QO2O3Q41Q!t}-O7Q!wP;!v0E1VO2S4;!sy0!u_F!sd'YO2S4<!tY-g00e@S4=Q3xO1Q3u!y8N!u<Y3!x;-4O2S4>!vwO>!sa'3!xv+?O3S4@!uZ$;!y%E!u%W<!t'$!tvJ!tX%5!tX-!tAW>g00ebS4AQ!z7K?Q4A!|D'!vv$B!xT-O7Q!xQC!t'@!}8$48!tX'!sr+!}-W@!zzU>!uA,8O8O8g00fI!s],yO2S4Cg00fkf0f2g00g]S4Dg00h7S4Eg00hWS4FO2Q33Q!s6$i7f0f2O2Q4FO3dg00ic!yl$uf1O3O4S4Gi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Ob$;i2<4__x!#Bv$<i2=4__x!#JJ$=i2>4__x4!s4$>i2?4__x5!s4$?Q!#@k2!#Bk+f3!#BM,f2!#B>+f3Q1Kf4!#DV/f4Q1QO!sM&!#BJ,!#`d%f3!#BH,!#a&&2}f1!sf+1f2O2S4H!#aP6!sL&4HQ!#`;'!#_w+Kf5!#`302Q!#`'+!u3&6!u1'Q1Kf3f4O2f5!tf%6f!sP$!#IO&!s+012;!s+$<!s+$=!s+$>!s+$?f0p+01ffFfGfMfNf2fKp+01]O8i2@7__arith!wn$@fCf0O1O4Q3Nei2A2H!wj%Ai2B2H!x+%Bf:f0O6!sV$A!s8$5f9!s8+!wp%!#U>%2!s00!sd&0!#]0$!s4%!sf%!sZ%!#H0$i2C1x!s1$Cf3f2f1f0O4n2012!#Pk$0002014112C!s7+Q3:!#LO%0Q3?!#I\1=f<O!vs&@f5f=O!#I\%4!s@$3!vm,0123Q3>O1f0Q4D!sz$?O2!u4'Q37Q3>f;f:!#ad'i2D2I!#X#$D!s+$2i2E2hi!s2$Ei2F2lo!s2$F!u<$2i2G1zn200112701012112G12Gi2H1a!sP$Hp+01Fp+01AO6i2I2H!w%%Ii2J2Hk!s2$Ji2K1!s1%Ki2L1!sH%L!{z&2|Q35Q37!so$!#Vp$!y@4K!s+$LQ3U!vH$!#js&D!$tf&S4I!s?3!$oS$S4J!s?3!$O|$S4K!s?3!$fS$S4L!s<0!$fY$S4MO2S4NO2S4OO2S4P!}<&FQ!so5!$Jj$S4Q!s?3!$E9$S4R!s?3!$@2$S4S!s?3!$;U$S4T!s?3!$7J$S4U!s<0!$7P$S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\!ss2!$1~%S4]!s?3!$+`$S4^!s?3!$#l$S4_!s?3!#{J$S4`!s?3!#wR$S4a!s?3!#t%6H!#w[14bO4S4c!sa3!~t$H!#C[%d!sn6G!sn3eO4S4f!sk0!#tW?FO2O1S4!%:q&4g!#tW0S4hO4S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2Q3UQ4IQ4Pg00jBS4q!tR&Cp+01E!x0&0Q23fwp+01Ap+01@f0Q20g00kXS4r!#RD&`O1O1S4sO1S4t!#LQ&!#L3&!#KF&Q!#K=%!#E[GuO2S4uQ41Q!#?M'Q4CQ4G!#;u$!#;i$!#;`$Q1@Q1uQ34O2f!#d^$@S4vp-0!tWE!#ELr!#KQ%0O2S4w!#ELNwQ4BO3S4x!#E<~!#E<$!tfJx!#E<1g00l8S4y!sZ7f2O6S4z!#D4$!wk9i2M4__p!#;G$M!wc$!#>V+!vP$!#9c$Q2!#E4&{!#>Y5!sO+4{!#>Z%f0!#=f%12Mf0Q!#>h&Q20!}D&I!}D&|!#>o&Q34Q34O3S4}!#::'@O4!#8?%CQ20Q4rg00l\S4~Q23O1!}`$50eQ50eO:!|D$JQ4OQ!|?92Q24fs!|?12Q4tQ!zR~!zRF2O2S51!zRN5!}1$3S52!zR~!zR%!tfJ!tX&!#Lh,!z2A!z&:!#FC'Q22!z&%53!z&8!sO&53!z&C2Q!yu$!yg;2Q4rQ4~Q24!yb'4eQ54!yb'KQ4N!yb:6Q2=fc!yb16Q!#6v+!s%~!s%94s!$&/355!s956!s93!s$E!#9+au!{Q,!$+}$30O1S57O1S58O2S59!#9<H58!#9<+!}e~!}eD6O2S5!#[XN5:Q59O3S5;!}e~!}e&!tfI!tX&!}ec6!}e,6!we$S5<!}e8!sO&5<!}eC6Q!#8\,58!#PN&!}p66!}p'=!zc$3S5=eQ5=eO:S5>!}s$LQ4M!}s:>Q2?fk!}s1>!}s'!#l~$5?!{]q!#]G$5@!{RI!sX+!#Am'5A!{Z~!{ZD>O2S5B!{ZOBQ5@O3S5C!{Z~!{Z&!tfI!tX&!{Zc>!{Z,>!xG/D!{_8!sT&5D!{_C>!{_/!s}&!#AB$5E!{g9>!{g'?!{g'FeQ5FeO:!{[:AQ2Cfj!{[1A!#A4~!#A4HAO2S5G!yqOG!#A4%H!yq~!yq&!tfI!tX&!yqcA!yq,A!#A4%I!yl8!sO&5I!ylCA!#A4@A!yY'C!yY'JeQ5JeO:O4!s$%Q3UQ4\Q4p!#AE&[Q!#6\%QQ4Z!z#:LQ2Nf_!z#1L!z#~!z#JLO2S5K!z#OK!z#&L!z#~!z#&!tfI!tX&!z#cL!z#,L!z#&M!z#8!sO&5M!z#CL!z#AL!z#'N!z#'NeQ5N!#H5&RQ4Y!yb:OQ2Qf[!yb1OQ4rQ55!#Eor7O1S5OO2S5P!#=;H5O!#Eg~!#EgL!u&$Q!{?OQQ5PO3S5R!{?~!{?&!tfI!tX&!{?c!%zY'Q2O!we$S5S!{?8!sO&5S!{?CO!#Eg/O!#Eg=O!{J'Q!{J'TeQ5T!{J'SQ4X!{J:9Q2SfW!{J19!#6-~!#6-H9O2S5U!ymOU!#6-%V!ym~!ym&!tfI!tX&!ymc9!ym,9!#6-%W!ym8!sO&5W!ymC9!#6-@9!yb'S!yb'XeQ5X!yb'TQ4W!yb:<Q2UfS!yb1<Q4rQ56O1S5Y!#61o!#Tw$ZO2S5[!#61IZ!#LA-\!{E~!{ED<O2S5]!{EO]Q5[O3S5^!{E~!{E&!tfI!tX&!{Ec<!{E,<!wh$S5_!{E8!sO&5_!{EC<!#64/Z!#L7%`!{S9<!{S'U!{S'aeQ5a!{S'UQ4V!{S:VQ1sfO!{S1VQ5?Q!#S3~!#S3DVO2S5b!ypOb!#S3%c!yp~!yp&!tfI!tX&!ypcV!yp,V!#S3-d!yu8!sT&5d!yuCV!yu%!#Rx:V!yg&1s!#Zh$eO3S5feQ5f!#R{<WQ2XfN!ya1W!#<r~!#<rHWO2S5g!yaOg!#<r%h!ya~!ya&!tfI!tX&!yacW!ya,W!#<r%i!y\8!sO&5i!y\CW!#<r@W!#4E&X!#4E&jeQ5j!#R{,!#S#']Q4o!yn91aQ1ifJ!yn01a!yn~!ynI1aO2S5k!ynOk!yn&l!yn~!yn&!tfI!tX&!ynb1a!yn+1a!yn&m!yn7!sO'5m!ynB1a!yn@1a!#4L&i!yn'neQ5n!#;5&^Q4n!yb:gQ1lfF!yb1g!yb~!ybJgO2S5o!ybOo!yb&p!yb~!yb&!tfI!tX&!ybcg!yb,g!yb&q!yb8!sO&5q!ybCg!ybAg!yb'l!yb'reQ5r!yb'_Q4m!yb:qQ1sfB!yb1q!#Aq~!#AqG1qO2S5s!ybOs!#Aq%t!yb~!yb&!tfI!tX&!ybcq!yb,q!#Aq-u!yg8!sT&5u!ygCq!#Aq?1qQ!#Ad$veQ5v!y]'`Q4l!y]:tQ1wf>!y]1tQ4rQ3^!#`,r5O1S5wO2S5x!wN'!#PzAw!#`,~!#`,K1tO2S5y!{:OyQ5xO3S5z!{:~!{:&!tfI!tX&!{:ct!{:,t!we$S5!$8Y7!sO'5!$8YB1t!#Pw/w!#`,<!zT%4~Q1w!#6%&|eQ5|!{J'aQ4k!{J:xQ1zf:!{J1!&#\7!s25!sJ15!&Er7!s$3S5}!#=j~!#=jG5}O2S5~!zrO~!#=j$60!zr~!zr&!tfI!tX&!zrb5}!zr+5}!#=j$61!zr7!sO'61!zrB5}!#=j?5}!zg'!$J?/!z1F!s;-!%;1C62O!%?k01O1O3e!|=,x!tT'z!sA&!|6&cQ4j!|6:yQ4bf6!|606!$AT~!$ATH62O2S63!{1N63!{1&4!{1~!{1%!tfJ!tX&!{1b62!{1+6!$AT%65!{17!sO'65!{1B6!$AT@6!$AT&4b!z3%6!yy0yQ!s7$!yo&fQ4i!yo94dQ4ef2!yo04d!yo+!u]$!yu6r!%5$$2!ywC!$Lf93O6!sXR4O6!xyY!z4$4>Q49O3S67Q4AQ67!zoIBQ4AQ!$kt3!y+>;!y2%i2N4__p!$cG$N!vd-Ef1Q1Ef!$eo+Q1Kf!$tz%68Q68!x]'!y#'!$e/$M!s+$N!y3%!y\%4|!z,+4|!z,&9!yg&!zS,!sL'69!zH&p+01IO3!yc44d!yc'e!#4@$S6:eQ6:!#`a;1{Q4hf1!yM01{Q5YQ!#n6~!#n6C1{O2S6;!#4>N;!#n6$6<!#4>~!#4>$!tfI!tX&!#D=b{!#D=+{!#n6$6=!#D=7!sO&6=!#D=B{!#LL%!#n$81{!yY'h!yY'>eQ6>!#`a1!#`g%!%Sr$Hp+01Gp!$hG&DO4ei2O1D!t'$O!sK&!sF,!z:$C!sK$P3R1!$jW$Pi2Q2R9!s2$Q!$id$n2011!$kf$12!s/&!sF$6i2R2R8!s2$R!sRES2R7!s2$S!sRET2R!$m]$T!sR'1!sR<U2R!$n7$U!sREV2R!$t?$V!sREW2R!$oC$W!sREX2P!uR%Xi2Y2P!u2%Y!s^21!s^5Z2P!u2%Z!sRE[2P!u2%[!sRE\2P!u2%\!sRE]2P!#6Z$]!sRE^2P!$^z$^!sRC!xRE_2Q!ur%_i2`2Q!uR%`!tREa2Q!uR%a!sREb2Q!uR%b!sREc2Q!uR%c!uRb1i2d2CX!s2$di2e2WM!s2$ei2f2MU!s2$fi2g2LC!s2$g!s+$2i2h2m'!s2$hi2i1m!s1$ii2j2P!$ry$ji2k1t!s1$ki2l3ct!$v_$lo").
Qed.

(* [comment removed for export] *)
Lemma zeros32_hdr : forall m A, fill_at m A 32 0 ->
  rw_cells asegs m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof. intros m A H. eapply rw_cells_recast; [exact H | cbn; tauto | vm_compute; reflexivity | reflexivity]. Qed.

(* [comment removed for export] *)
Lemma mtx_to_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 b)].
Proof.
  intros m b Hb H. eapply rw_cells_recast; [exact H | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes app]. replace b with (b + 256 * 0) at 1 by lia. rewrite (le4_two_bytes b 0) by lia. reflexivity.
Qed.
Lemma mtx_of_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 b)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Proof.
  intros m b Hb H. eapply rw_cells_recast; [exact H | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes app]. replace b with (b + 256 * 0) at 2 by lia. rewrite (le4_two_bytes b 0) by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Definition large_post (RNG : footprint) (sp : word) (a n ctx t PA nres nsec nres' lo : Z) (m : amem)
    (RNG' : footprint) (m' : amem) : Prop :=
  let size := needed_size n in let ms := sec_map_size n in let res := a + 4096 in let ue := res + size in
     fp_le RNG RNG' /\ fp_bw RNG'
  /\ a mod 4096 = 0 /\ ablk a (a + ms) /\ a + ms <= ATOP            (* [comment removed for export] *)
  /\ munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
            (AINSTANCE + 112, AINSTANCE + 720); (t + 2800, t + 3168);
            (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres')]%Z m m'
  /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
     (* [comment removed for export] *)
  /\ rw_cells asegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec);
                          CB (Z.to_nat (4096 - 32)) (repeat (Z_to_bv 8 0) (Z.to_nat (4096 - 32)))]
  /\ rw_cells asegs m' res [CB (Z.to_nat (ms - 4096)) (repeat (Z_to_bv 8 0) (Z.to_nat (ms - 4096)))]
  /\ fill_at m' (shad a) 512 0xfa
  /\ fill_at m' (shad a + 512) (size / 8) 0
  /\ fill_at m' (shad a + 512 + size / 8) (ms / 8 - 512 - size / 8) 0xfa
  /\ rng RNG' a ms /\ rng RNG' (shad a) (ms / 8)
     (* [comment removed for export] *)
  /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
  /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]
  /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) 32 /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) 512
  /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) 16
  /\ (exists sj', u64arr asegs m' (t + 2800) sj' /\ length sj' = 46%nat)
  /\ rw_cells asegs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)]
  /\ ((nsec <> nres /\ nres' = nres)
      \/ (nsec = nres /\ nres' = nres + 16384
          /\ rw_cells asegs m' (PA + 8 * nres + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))]
          /\ rng RNG' (PA + 8 * nres) 131072))
  /\ nres' <= 1048576
  /\ large_cells ctx t PA m'.

(* [comment removed for export] *)
Lemma c8x4_of_junk : forall m A, junk_at m A 32 -> exists w1 w2 w3 w4 : word, rw_cells asegs m A [C8 w1; C8 w2; C8 w3; C8 w4].
Proof.
  intros m A J. destruct (junk_split m A 16 16 J ltac:(lia) ltac:(lia)) as [J1 J2].
  destruct (c8c8_of_junk m A J1) as (w1 & w2 & H1). destruct (c8c8_of_junk m (A + 16) J2) as (w3 & w4 & H2).
  exists w1, w2, w3, w4. apply (proj2 (rw_cells_app asegs m A [C8 w1; C8 w2] [C8 w3; C8 w4])). split; [exact H1| exact H2].
Qed.

(* [comment removed for export] *)
Lemma lxor63 : forall k, 0 <= k <= 63 -> Z.lxor k 63 = 63 - k.
Proof.
  apply (range_by_compute (fun k => Z.lxor k 63 = 63 - k) (fun k => Z.lxor k 63 =? 63 - k) 0 63); [| vm_compute; reflexivity].
  intros z Hz. apply Z.eqb_eq. exact Hz.
Qed.

(* [comment removed for export] *)
Definition large_tail_post (sp0 : Z) (vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v gp tp a0 : word) (F : bvmap 5 word) (fc : bv 32)
    (a ms size PA nres' nsec lo : Z) (fj : list byte) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 sp0) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom asegs)
    /\ munch [(sp0 - 96, sp0); (a + 24, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp0
    /\ rw_cells asegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec)]
    /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
    /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]
    /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) 32 /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) 512
    /\ rw_cells asegs m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ junk_at m' (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) 16
    /\ rw_cells asegs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)].

Lemma large_tail_spec : forall RNG (sp0 : Z) (vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v : word)
    ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s4 s6 s7 s8 s9 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a ms size PA nres' nsec k lo : Z) (srt : byte) (fj jstats jbsl jglob jslot : list byte),
  stk asegs m lo (sp0 - 96) -> ATOP <= lo -> lo <= sp0 - 96 -> sp0 < 2^64 ->
  mem_inv asegs m ->
  rw_cells asegs m (sp0 + -96) [CB 8 fj; C8 v9; C8 v8; C8 v7; C8 v6; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)] ->
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 nsec)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 srt] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats] -> rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 1)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob] ->
  rw_cells asegs m (PA + 8 * nsec) [CB 8 jslot] ->
  ablk a (a + ms) -> a + ms <= ATOP -> (a + ms <= PA \/ PA + 8388608 <= a) ->
  ablk PA (PA + 8388608) -> PA + 8388608 <= ATOP -> 0 <= nsec -> 8 * nsec + 8 <= 8388608 -> 0 <= nres' < 2^64 ->
  73728 <= ms <= 536821760 -> 34 <= k <= 47 ->
  rng_aimg RNG -> rng RNG lo (sp0 - lo) -> rng RNG a ms -> rng RNG (PA + 8 * nsec) 8 ->
  evtF asegs RNG (large_tail_post sp0 vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v gp tp a0 F fc a ms size PA nres' nsec lo fj m)
    (MS (mkR ra (Z_to_bv 64 (sp0 + -96)) gp tp t0 t1 t2 (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2b0))) (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40))) a0 a1 a2 (Z_to_bv 64 nsec) a4 a5 a6 a7
             (Z_to_bv 64 ms) (Z_to_bv 64 k) s4 (Z_to_bv 64 a) s6 s7 s8 s9 s10v s11v t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x264)) fc None m (seg_rom asegs)).
Proof.
  intros until jslot. intros ST CEIL LO SP64 MI FR I64 ZH INS SRT JST JBS MTX JGL JSL AHI ACE DAP PA0 PA1 NS0 NS1 NR MSB KB RIMG RSTK RCH RPS.
  pose proof AHI as AHI0. pose proof PA0 as PA00. clear AHI PA0. destruct (ablk_int _ _ AHI0) as (kA & AHI & AHIa & AHIb & AHIc & AHId). destruct (ablk_int _ _ PA00) as (kP & PA0 & PA0a & PA0b & PA0c & PA0d).   (* [comment removed for export] *)
  atop_facts.
  pose proof (munch_refl [(sp0 - 96, sp0); (a + 24, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  box DAP.
  destruct (c8_of_junk m (PA + 8 * nsec) (ex_intro _ jslot JSL)) as [wj PAS]. clear JSL.
  step.                                                        (* [comment removed for export] *)
  zstep. rewrite (lxor63 k) by (clear -KB; lia).               (* [comment removed for export] *)
  box PAS. snapshot [(a + 24, a + 32)]%Z MUh WMh.
  step.                                                        (* [comment removed for export] *)
  carry PAS MUh WMh ltac:(ub DAP; clear -Y NS0 NS1 AHI AHIa AHIb AHIc AHId MSB; dlia). clear MUh WMh.
  zstep. zstep.                                                (* [comment removed for export] *)
  setreg 12 (Z_to_bv 64 (PA + 8 * nsec)) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; lia); clear -NS0 NS1; lia).
  box ZH. snapshot [(PA + 8 * nsec, PA + 8 * nsec + 8)]%Z MUp WMp.
  remember (PA + 8 * nsec) as PS eqn:HPS.
  step.                                                        (* [comment removed for export] *)
  subst PS.
  carry ZH MUp WMp ltac:(ub DAP; clear -Y NS0 NS1 AHI AHIa AHIb AHIc AHId MSB; dlia). clear MUp WMp.
  (* [comment removed for export] *)
  destruct (c8x4_of_junk _ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) (ex_intro _ jstats JST)) as (w1 & w2 & w3 & w4 & AST). clear JST.
  step. step.                                                  (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  zstep. zstep.                                                (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  (* [comment removed for export] *)
  destruct (junk_split _ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) (8 * (63 - k)) (512 - 8 * (63 - k)) ltac:(replace (8 * (63 - k) + (512 - 8 * (63 - k))) with 512 by (clear; lia); exists jbsl; exact JBS)
              ltac:(clear -KB; lia) ltac:(clear -KB; lia)) as [JB1 JB2].
  destruct (junk_split _ ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) 8 (512 - 8 * (63 - k) - 8) ltac:(replace (8 + (512 - 8 * (63 - k) - 8)) with (512 - 8 * (63 - k)) by (clear; lia); exact JB2)
              ltac:(clear; lia) ltac:(clear -KB; lia)) as [JBW JB3]. clear JB2 JBS.
  destruct (c8_of_junk _ _ JBW) as [wb BSL]. clear JBW. destruct JB1 as [bs1 JB1]. destruct JB3 as [bs3 JB3].
  remember ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k)) as BSB eqn:HBSB.
  replace ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) with (BSB + 104) in BSL by (subst BSB; clear; lia).
  replace ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k) + 8) with (BSB + 112) in JB3 by (subst BSB; clear; lia).
  step. if_cases KM; zify_cond KM.
  all: try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => let pcv := eval vm_compute in (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x2a8) in constr_eq pcq pcv; step end.   (* [comment removed for export] *)
  all: zstep; zstep.                                           (* [comment removed for export] *)
  all: setreg 11 (Z_to_bv 64 BSB) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; lia); subst BSB; clear -KB; lia).
  all: step.                                                   (* [comment removed for export] *)
  all: zstep.                                                  (* [comment removed for export] *)
  2: step; step. 1: step; step.                                (* [comment removed for export] *)
  (* [comment removed for export] *)
  all: destruct (c8c8_of_junk _ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) (ex_intro _ jglob JGL)) as (g0 & g1 & GL); clear JGL.
  all: zstep.                                                  (* [comment removed for export] *)
  all: assert (AMO1 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0))) = true) by (apply amo_alignedD_intro; [clear; lia| reflexivity]).
  2: amo_stepA AMO1. 1: amo_stepA AMO1.                                       (* [comment removed for export] *)
  all: zstep.                                                  (* [comment removed for export] *)
  all: assert (AMO2 : amo_aligned AD (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c8))) = true) by (apply amo_alignedD_intro; [clear; lia| reflexivity]).
  2: amo_stepA AMO2. 1: amo_stepA AMO2.                                       (* [comment removed for export] *)
  all: step.                                                   (* [comment removed for export] *)
  (* [comment removed for export] *)
  all: apply (mtx_of_C4 _ 1 ltac:(clear; lia)) in MTX.
  all: step.                                                   (* [comment removed for export] *)
  (* [comment removed for export] *)
  all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step. all: step.                                            (* [comment removed for export] *)
  all: lazymatch goal with FRM : rw_cells asegs ?mm (?spz + -96) (CB 8 _ :: _) |- _ => lazymatch goal with STK : stk asegs mm ?loz _ |- _ => release_frame FRM STK spz end end.
  all: apply evtF_done; unfold large_tail_post; do 15 eexists; split; [reflexivity|].
  all: split; [assumption|]. all: split; [assumption|]. all: split; [assumption|]. all: split; [assumption|].
  all: split; [exact ZH|]. all: split; [assumption|]. all: split; [assumption|].
  all: split; [exact (junk_of_cells _ _ _ AST)|].
  all: split.
  1,3: subst BSB; replace 512 with (8 * (63 - k) + (512 - 8 * (63 - k))) by (clear; lia);
       apply junk_merge; [exists bs1; exact JB1 | | clear -KB; lia| clear -KB; lia];
       replace (512 - 8 * (63 - k)) with (8 + (512 - 8 * (63 - k) - 8)) by (clear; lia);
       apply junk_merge; [ | | clear; lia | clear -KB; lia];
       [ replace ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) with ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k) + 104) by (clear; lia); exact (junk_of_cells _ _ _ BSL)
       | replace ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k) + 8) with ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k) + 112) by (clear; lia); exists bs3; exact JB3 ].
  all: split; [assumption|]. all: split; [| assumption].
  all: exact (junk_of_cells _ _ _ GL).
  Unshelve. all: try (apply ref_ro_addr_false; right; lia).
Qed.

(* [comment removed for export] *)
Lemma slog_smear_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ms : Z),
  73728 <= ms <= 536821760 -> ms mod 4096 = 0 ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => exists a6',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (cb_sm ms)) (Z_to_bv 64 6148914691236517205) a3 (Z_to_bv 64 3689348814741910323)
                    (Z_to_bv 64 1085102592571150095) a6' a7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x21c)) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x1b8)) fc None m (seg_rom asegs)).
Proof.
  intros until ms. intros MSB M4 RIMG. pose proof (slog_facts ms MSB M4) as [CSR CLZ].
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. setreg 11 (Z_to_bv 64 (cb_sm ms)) ltac:(reflexivity).
  apply evtF_done. eexists. reflexivity.
Qed.

(*             (speed,      follow-up, edition 2): StepF's call_sp with, in the CONTINUATION before post_call, one
   hypothesis H cleared (the callee's own target region, the fact post_call would drop) and the caller's other memory facts
   boxed (box_mem: rw_cells / u64arr / stk at the caller's memory m, and the munch facts into m other than the         
   munch_refl at m). This file's post_call (the per-fact slia transport above) then sees only the         ; the callee's
   side goals still see every fact. The boxed facts are carried over the          in their own sentences, each with a
   small clear-list (carry_lits for the literal addresses, carry per fact, carry_munch for munch facts); drop_boxed_stk
   drops the stk fact as post_call did (the callee's frame lies inside it); no_boxed checks that none is left. *)
Local Ltac box_mem m :=
  repeat match goal with
  | H : rw_cells _ m _ _ |- _ => box H
  | H : u64arr _ m _ _ |- _ => box H
  | H : stk _ m _ _ |- _ => box H
  | H : munch _ ?mq m |- _ => tryif constr_eq mq m then fail else box H
  end.
Local Tactic Notation "callb" uconstr(SPEC) hyp(H) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ eapply SPEC | clear H; box_mem m; post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.
Local Tactic Notation "call_sp_box" uconstr(SPEC) hyp(H) :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; callb SPEC H; unname_sp
  | |- evtF _ _ _ (MS (mkR _ (Z_to_bv 64 (bv_unsigned ?sp + ?k)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _) =>
      name_sp sp k; callb SPEC H; unname_sp
  | _ => callb SPEC H
  end.
Local Ltac carry_lits MUx WMx tac :=
  lazymatch type of MUx with munch _ ?m0 _ =>
    repeat match goal with
    | H : boxed (rw_cells _ m0 ?A _) |- _ => is_Zlit A; carry H MUx WMx tac
    end
  end.
Local Ltac fp_findT tac := first [ apply Exists_cons_hd; cbn [fst snd]; split; tac | apply Exists_cons_tl; fp_findT tac ].
Local Ltac carry_munch H MUx tac :=
  unbox H;
  lazymatch type of H with munch ?Wq ?mq ?m0 =>
  lazymatch type of MUx with munch ?W m0 ?m1 =>
    apply (munch_trans Wq mq m0 m1) in H;
    [ | eapply (munch_weaken W Wq m0 m1);
        [ apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; right; fp_findT tac | ]); apply Forall_nil
        | exact MUx ] ]
  end end.
Local Ltac drop_boxed_stk MUx :=
  lazymatch type of MUx with munch _ ?m0 _ => repeat match goal with H : boxed (stk _ m0 _ _) |- _ => clear H end end.
Local Ltac no_boxed MUx :=
  lazymatch type of MUx with munch _ ?m0 _ =>
    lazymatch goal with
    | H : boxed (rw_cells _ m0 _ _) |- _ => fail 100 "still boxed:" H
    | H : boxed (u64arr _ m0 _ _) |- _ => fail 100 "still boxed:" H
    | H : boxed (stk _ m0 _ _) |- _ => fail 100 "still boxed:" H
    | H : boxed (munch _ _ m0) |- _ => fail 100 "still boxed:" H
    | _ => idtac
    end
  end.

(*             (speed,     ): large_spec's proof from the K5 test on, as its own lemma over the context
   printed there (Qed split; literal addresses written back as symbol + offset; the ATOP bounds re-derived). *)
Lemma large_spec_tail : forall
    (RNG : footprint)
    (R : Type)
    (K : Z -> itree node (exc R))
    (K2 : Z -> Z -> itree node (exc R))
    (Q : R -> footprint -> machine_state -> Prop)
    (FRESH : Z -> bool)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word)
    (fc : bv 32)
    (m : amem)
    (n ctx t PA nres nsec lo : Z)
    (sj : list word)
    (sorted : Z)
    (jstats jbsl jglob jslot : list byte)
    (CEIL : ATOP <= lo)
    (LO : lo <= bv_unsigned sp - 496)
    (m0 : amem)
    (MI : mem_inv asegs m0)
    (TP : tp = Z_to_bv 64 ATP)
    (N : 1 <= n <= 2 ^ 29 - 2 ^ 16)
    (PRIM : is_primary n = false)
    (LC : large_cells ctx t PA m)
    (CX0 : sclr ctx 65536)
    (CX1 : ctx + 4096 <= ATOP)
    (T0 : sclr t 4096)
    (T1 : t + 4096 <= ATOP)
    (CT2 : boxed (ctx + 4096 <= t \/ t + 4096 <= ctx))
    (m2 x14 x30 x32 : amem)
    (LSJ : length sj = 46%nat)
    (ms : Z := sec_map_size n)
    (m3 : amem)
    (INS : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 nsec)])
    (SRT : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 sorted)])
    (JST : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats])
    (JBS : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl])
    (MTX : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])
    (JGL : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob])
    (PA1 : PA + 8388608 <= ATOP)
    (PAL : boxed (PA mod 4096 = 0))
    (NSR : 0 <= nsec <= nres)
    (NRM : boxed (nres mod 16384 = 0))
    (NRB0 : nres <= 1048576)
    (DPT : boxed (PA + 8388608 <= t \/ t + 4096 <= PA))
    (DPC : boxed (PA + 8388608 <= ctx \/ ctx + 4096 <= PA))
    (RNG' : footprint)
    (RIMG : rng_aimg RNG')
    (RSTK : rng RNG' lo (bv_unsigned sp - lo))
    (RCTX : rng RNG' ctx 4096)
    (RT : rng RNG' t 4096)
    (RPA : rng RNG' PA (8 * nres))
    (CXI : AddrAU.img_hi <= ctx)
    (TIC : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t))
    (FROK : forall a : Z, FRESH a = true -> ablk a (a + ms) /\ (a + ms <= t \/ t + 4096 <= a) /\ (a + ms <= ctx \/ ctx + 4096 <= a) /\ (a + ms <= PA \/ PA + 8388608 <= a) /\ fill_at m (shad a) (ms / 8) 0)
    (UNR : forall (a : Z) (RNG' : footprint) (ms' : machine_state), FRESH a = false -> 0 < a -> a mod 4096 = 0 -> a + ms <= ATOP -> fp_le RNG RNG' -> implS asegs RNG' (K a) (epostF Q) ms')
    (KONT1 : forall (a : Z) (RNG' : footprint) (m' : amem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), FRESH a = true -> nsec <> nres -> large_post RNG sp a n ctx t PA nres nsec nres lo m RNG' m' -> implS asegs RNG' (K a) (epostF Q) (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)))
    (SHAPE2 : forall a : Z, FRESH a = true -> nsec = nres -> nres + 16384 <= 1048576 -> K a = ebind (enode (NMmap (PA + 8 * nres) 131072 3 50) (adec_mmap ATOP 131072 3)) (K2 a))
    (UNR3 : forall (a : Z) (RNG' : footprint) (ms' : machine_state), FRESH a = true -> nsec = nres -> 1048576 < nres + 16384 -> implS asegs RNG' (K a) (epostF Q) ms')
    (UNR2 : forall (a r : Z) (RNG' : footprint) (ms' : machine_state), r <> PA + 8 * nres -> 0 < r -> r + 131072 <= ATOP -> implS asegs RNG' (K2 a r) (epostF Q) ms')
    (KONT2 : forall (a : Z) (RNG' : footprint) (m' : amem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word), FRESH a = true -> nsec = nres -> large_post RNG sp a n ctx t PA nres nsec (nres + 16384) lo m RNG' m' -> implS asegs RNG' (K2 a (PA + 8 * nres)) (epostF Q) (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)))
    (PA00 : ablk PA (PA + 8388608))
    (kP : Z)
    (PA0 : 0 <= kP <= 1)
    (PA0a : AddrAU.img_hi <= PA)
    (PA0b : 17594333495296 * kP <= PA)
    (PA0c : PA + 8388608 <= 2147446784 + kP * 18446744073709551616)
    (PA0d : PA + 8388608 <= ATOP)
    (NB : 64512 < n)
    (RZ : rz_size n = 2048)
    (RSR : n <= rounded_size n <= n + 7)
    (RSM : boxed (rounded_size n mod 8 = 0))
    (size : Z := needed_size n)
    (NSE : size = rounded_size n + 4096)
    (MSE : boxed (ms = (size + 4095) / 4096 * 4096 + 4096))
    (MSR : size + 4096 <= ms <= size + 8191)
    (MSM : boxed (ms mod 4096 = 0))
    (MSB : 73728 <= ms <= 536821760)
    (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
    (MS4 : ∃ q : Z, ms = 4096 * q)
    (junk : list byte)
    (FR : rw_cells asegs m3 (bv_unsigned sp + -96) [CB 8 (firstn 8 (firstn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 (firstn 80 (firstn 88 junk))))))))))); C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    (HWL : Forall (fun iv : Z * Z => (iv.2 <= AIMG_LO \/ AIMG_HI <= iv.1) /\ (iv.2 <= ctx + 152 \/ ctx + 160 <= iv.1) \/ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x58)) <= iv.1 /\ iv.2 <= (addr! (AddrAU.d__ZL11ioctl_table + 0x1908))) [(bv_unsigned sp - 496, bv_unsigned sp)])
    (GNM : rw_cells asegs m3 (addr! (AddrAU.sec_got_lo + 0x48)) [C8 (Z_to_bv 64 (AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE))])
    (NAME : rw_cells asegs m3 (AddrAU.d__ZN11__sanitizer22SecondaryAllocatorNameE) [C8 (Z_to_bv 64 (addr! (AddrAU.sec_rodata_lo + 0x92ad)))])
    (TI : rw_cells asegs m3 (AddrAU.d__ZN6__asanL14tsd_key_initedE) [C1 (Z_to_bv 8 1)])
    (TK : rw_cells asegs m3 (AddrAU.d__ZN6__asanL7tsd_keyE) [C4 (Z_to_bv 64 0)])
    (T88 : rw_cells asegs m3 (addr! (AddrAU.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 (AddrAU.d___pthread_tsd_main))])
    (TSD : rw_cells asegs m3 (AddrAU.d___pthread_tsd_main) [C8 (Z_to_bv 64 ctx)])
    (I64 : rw_cells asegs m3 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)])
    (K0 : size <= ms)
    (a : Z)
    (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
    (HFR : FRESH a = true)
    (FPLE : fp_le RNG RNG')
    (BW : fp_bw RNG')
    (AAL : a mod 4096 = 0)
    (A0 : 0 < a)
    (ACE : a + ms <= ATOP)
    (WM2 : wmono asegs m0 m3)
    (ZCH : rw_cells asegs m3 a [CB (Z.to_nat ms) (repeat (Z_to_bv 8 0) (Z.to_nat ms))])
    (RCH : rng RNG' a ms)
    (RSCH : rng RNG' (shad a) (ms / 8))
    (DAT : boxed (a + ms <= t \/ t + 4096 <= a))
    (DAC : boxed (a + ms <= ctx \/ ctx + 4096 <= a))
    (DAP : boxed (a + ms <= PA \/ PA + 8388608 <= a))
    (AHI0 : ablk a (a + ms))
    (kA : Z)
    (AHI : 0 <= kA <= 1)
    (AHIa : AddrAU.img_hi <= a)
    (AHIb : 17594333495296 * kA <= a)
    (AHIc : a + ms <= 2147446784 + kA * 18446744073709551616)
    (AHId : a + ms <= ATOP)
    (NSB : nsec < 1048576)
    (CW : Z)
    (ECW : boxed (CW = (if nsec =? nres then 131072 else 0)))
    (CWF : 0 <= CW <= 131072 /\ 8 * nres + CW <= 8388608)
    (SZ8 : size mod 8 = 0)
    (SZP : 0 < size)
    (SH1 : (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a)
    (SH2 : shad a + ms / 8 <= 17594333495296)
    (SH3 : shlen ms = ms / 8)
    (SH4 : shlen 4096 = 512)
    (SH5 : shad (a + 4096 + size) = shad a + 512 + size / 8)
    (SH6 : shlen (ms - 4096 - size) = ms / 8 - 512 - size / 8)
    (kS : Z)
    (ASD : 0 <= kS <= 1)
    (ASDa : a + ms <= shad a + kS * 18446744073709551616)
    (ASDb : shad a + ms / 8 + 8 <= a + (1 - kS) * 18446744073709551616)
    (kT : Z)
    (TBND : 0 <= kT <= 1)
    (TBNDa : t + 4096 <= 2147446784 + kT * 18446744073709551616)
    (TBNDb : 17594333495296 * kT <= t)
    (kC : Z)
    (CBND : 0 <= kC <= 1)
    (CBNDa : ctx + 65536 <= 2147446784 + kC * 18446744073709551616)
    (CBNDb : 17594333495296 * kC <= ctx)
    (MUA : munch [(bv_unsigned sp - 496, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168); (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)] m m3)
    (WMA : wmono asegs m m3)
    (SHU : rw_cells asegs m3 (shad a + 512) [CB (Z.to_nat (size / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (size / 8)))])
    (K1 : a <> 0)
    (PCB : poison_cells m3)
    (Q1 : rw_cells asegs m3 (addr! (AddrAU.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 (AddrAU.d__ZN11__sanitizer14PageSizeCachedE))])
    (Q2 : rw_cells asegs m3 (AddrAU.d__ZN11__sanitizer14PageSizeCachedE) [C8 (Z_to_bv 64 4096)])
    (Q4 : rw_cells asegs m3 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)])
    (Q5 : rw_cells asegs m3 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)])
    (RSH1 : rng RNG' (shad a) 512)
    (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : word)
    (POST : rw_cells asegs m3 (shad a) [CB (Z.to_nat 512) (repeat (Z_to_bv 8 250) (Z.to_nat 512))])
    (RSH2 : rng RNG' (shad (a + 4096 + size)) (ms / 8 - 512 - size / 8))
    (x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 : word)
    (POST0 : rw_cells asegs m3 (shad (a + 4096 + size)) [CB (Z.to_nat (ms / 8 - 512 - size / 8)) (repeat (Z_to_bv 8 250) (Z.to_nat (ms / 8 - 512 - size / 8)))])
    (CT0 : boxed (rw_cells asegs x30 (ctx + 152) [C8 (Z_to_bv 64 t)]))
    (x31 : word)
    (MI0 : mem_inv asegs m3)
    (POST1 : stk asegs m3 lo (bv_unsigned sp + -96))
    (JSL2 : nsec < nres -> rw_cells asegs x32 (PA + 8 * nsec) [CB 8 jslot])
    (MUz : munch [(t + 2872, t + 2888); (a, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2ac)))] x32 m3)
    (WMz : wmono asegs x32 m3)
    (STATS : u64arr asegs m3 (t + 2800) (upd (upd sj (Z.to_nat 9) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 9) sj (Z_to_bv 64 0)) + 1))) (Z.to_nat 10) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 10) sj (Z_to_bv 64 0)) + ms))))
  , evtF asegs RNG' (fun ms' : machine_state => implS asegs RNG' (K a) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x29) TEmpty) (Some x23) TEmpty) (Some x17) (TNode TEmpty (Some (Z_to_bv 64 (a + 4096 + size))) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 size)) TEmpty) (Some (Z_to_bv 64 4096)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x128)))) (TNode (TNode (TNode TEmpty (Some x25) TEmpty) (Some (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)))) (TNode TEmpty (Some (Z_to_bv 64 (a + 4096))) TEmpty)) (Some x15) (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 4096 + size))) TEmpty) (Some (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 10) sj (Z_to_bv 64 0)) + ms))) (TNode TEmpty (Some x27) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x24) TEmpty) (Some (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2b0)))) (TNode TEmpty (Some (Z_to_bv 64 7)) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 a)) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x26) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -96))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 ms)) TEmpty) (Some (Z_to_bv 64 (a + 4096))) (TNode TEmpty (Some s10) TEmpty)) (Some x16) (TNode (TNode TEmpty (Some (Z_to_bv 64 (ms + a))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x28) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x15c))) fc None m3 (seg_rom asegs)).
Proof.
  intros RNG R K K2 Q FRESH ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n ctx t PA nres nsec lo sj sorted jstats jbsl jglob jslot CEIL LO m0 MI TP N PRIM LC CX0 CX1 T0 T1 CT2 m2 x14 x30 x32 LSJ ms m3 INS SRT JST JBS MTX JGL PA1 PAL NSR NRM NRB0 DPT DPC RNG' RIMG RSTK RCTX RT RPA CXI TIC FROK UNR KONT1 SHAPE2 UNR3 UNR2 KONT2 PA00 kP PA0 PA0a PA0b PA0c PA0d NB RZ RSR RSM size NSE MSE MSR MSM MSB SPR MS4 junk FR HWL GNM NAME TI TK T88 TSD I64 K0 a t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HFR FPLE BW AAL A0 ACE WM2 ZCH RCH RSCH DAT DAC DAP AHI0 kA AHI AHIa AHIb AHIc AHId NSB CW ECW CWF SZ8 SZP SH1 SH2 SH3 SH4 SH5 SH6 kS ASD ASDa ASDb kT TBND TBNDa TBNDb kC CBND CBNDa CBNDb MUA WMA SHU K1 PCB Q1 Q2 Q4 Q5 RSH1 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 POST RSH2 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 POST0 CT0 x31 MI0 POST1 JSL2 MUz WMz STATS.
  destruct PCB as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  step. if_cases K5; zify_cond K5. { exfalso. clear -K5 A0 SZP ACE MSR. lia. }       (* [comment removed for export] *)
  step. if_cases K6; zify_cond K6. { exfalso. clear -K6 A0 SZP ACE MSR. lia. }       (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  setreg 21 (Z_to_bv 64 a) ltac:(f_equal; clear; lia).
  (* [comment removed for export] *)
  lazymatch type of ZCH with rw_cells _ ?mq _ _ =>
    change (fill_at mq a ms 0) in ZCH;
    destruct (fill_split mq a 32 (ms - 32) 0 ltac:(replace (32 + (ms - 32)) with ms by (clear; lia); exact ZCH) ltac:(clear; lia) ltac:(clear -MSB; lia)) as [ZH ZR];
    destruct (fill_split mq (a + 32) (4096 - 32) (ms - 4096) 0 ltac:(replace (4096 - 32 + (ms - 4096)) with (ms - 32) by (clear; lia); exact ZR) ltac:(clear; lia) ltac:(clear -MSB; lia)) as [ZP ZU]
  end.
  clear ZCH ZR. apply zeros32_hdr in ZH. unfold fill_at in ZP, ZU. replace (a + 32 + (4096 - 32)) with (a + 4096) in ZU by (clear; lia).
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells asegs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 MUz WMz ltac:(ub DPT; ub DAP; clear -Y Y0 SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT T1 AHI AHIa AHIb AHIc AHId ACE MSB TIC; dlia); exact JSL2);
    clear JSL2 MUz WMz; rename JSL3 into JSL2 end.
  box STATS. box ZP. box ZU. box POST. box POST0. box SHU.   (* [comment removed for export] *)
  snapshot [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0)));
            (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z MUr WMr.
  snapshot [(a, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2ac)))]%Z MUq WMq.      (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  step. if_cases K7; zify_cond K7. { exfalso. clear -K7 MSB. lia. }                 (* [comment removed for export] *)
  (* [comment removed for export] *)
  zstep. step. zstep. step.                                    (* [comment removed for export] *)
  apply (mtx_to_C4 _ 0 ltac:(clear; lia)) in MTX.
  assert (AMO : amo_aligned AW (Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8))) = true) by (apply amo_alignedW_intro; [clear; lia| reflexivity]).
  amo_stepA AMO.                                               (* [comment removed for export] *)
  step. zstep. zstep. zstep.                                   (* [comment removed for export] *)
  amo_stepA AMO.                                               (* [comment removed for export] *)
  step. if_lit.                                                (* [comment removed for export] *)
  zstep. step. if_lit.                                         (* [comment removed for export] *)
  (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; rewrite Z.shiftr_div_pow2 by (clear; lia); clear -NSR NSB; Z.div_mod_to_equations; lia).
  step. if_lit.                                                (* [comment removed for export] *)
  (* [comment removed for export] *)
  pose proof (slog_facts ms MSB ltac:(ub MSM; exact Y)) as [CSR CLZ].
  eapply evtF_cut; [eapply slog_smear_spec; [exact MSB | ub MSM; exact Y | exact RIMG] |].     (* [comment removed for export] *)
  cbv beta; intros msB PB; destruct PB as (a6b & ->).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. step. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.                                (* [comment removed for export] *)
  (* speed: the last shift's zsimp failed two lia on the popcount product (3 s); its wrap rewrite done directly *)
  step. lazymatch goal with |- context [bv_unsigned (Z_to_bv 64 ?e)] => rewrite (unsigned_lit_wrap e) end. change (2 ^ 64) with 18446744073709551616.
  setreg 19 (Z_to_bv 64 (cb_clz (cb_sm ms))) ltac:(reflexivity).
  step. if_cases KQ; zify_cond KQ.
  - (* [comment removed for export] *)
    clear MUq WMq JSL2. subst nsec.
    assert (NRB : nres + 16384 <= 1048576) by (ub NRM; clear -NSB Y NSR; Z.div_mod_to_equations; lia).
    assert (ECW1 : CW = 131072) by (ub ECW; rewrite Z.eqb_refl in Y; exact Y).
    clear CWF. assert (CWF : CW = 131072 /\ nres + 16384 <= 1048576) by (split; [exact ECW1| exact NRB]).
    step.                                                      (* [comment removed for export] *)
    zstep. zstep. zstep.                                       (* [comment removed for export] *)
    setreg 11 (Z_to_bv 64 (PA + 8 * nres)) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; lia); clear -NSR; lia).
    step. step. step. step.                                    (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    apply evtF_done. rewrite (SHAPE2 a HFR eq_refl NRB).
    lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (rmapd_spec RNG' (K2 a) Q _ _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mm (PA + 8 * nres) 131072 lo) end.
    all: try lazymatch goal with
         | |- stk _ _ _ _ => rewrite unsigned_lit by (clear -SPR CEIL LO; lia); eass_fast
         | |- mem_inv _ _ => assumption
         | |- rmap_cells _ => unfold rmap_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end); assumption
         | |- rng _ AddrAU.img_lo _ => exact RIMG
         | |- @eq word _ _ => reflexivity
         | |- rng _ _ (_ - _) => rewrite unsigned_lit by (clear -SPR CEIL LO; lia); eapply rng_sub'; [exact RSTK|]; clear -SPR CEIL LO; lia
         | |- (_ + 8 * _) mod 4096 = 0 => ub NRM; ub PAL; clear -Y Y0 NSR; Z.div_mod_to_equations; lia
         end.
    all: try (unfold AIMG_HI; rewrite ?unsigned_lit by (clear -SPR CEIL LO; lia); clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF; lia).
    { (* [comment removed for export] *) intros r RNG'' ms' NE R0 RCE. eapply UNR2; [exact NE | exact R0 | exact RCE]. }
    (* [comment removed for export] *)
    intros RNG'' mc q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 PM.
    destruct PM as (FPLE2 & PCE & MUc & WMc & MIc & STc & ZC & RPC & RSPC & BW2 & RCc).
    rewrite unsigned_lit in MUc, STc by (clear -SPR CEIL LO; lia).
    (* [comment removed for export] *)
    xport FR MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport I64 MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport INS MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport SRT MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport JST MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport JBS MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport MTX MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    xport JGL MUc WMc ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB SH1 SH2; dlia).
    (* [comment removed for export] *)
    xport ZH MUc WMc ltac:(ub DAP; clear -Y SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF AHI AHIa AHIb AHIc AHId ACE MSB; dlia).
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr2 : munch Wr ma mc) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MUc]; unfold sub_fp; cbn [outside]; clear -CWF; intros q Hq; lia]);
      assert (WMr2 : wmono asegs ma mc) by (eapply wmono_trans; [exact WMr | exact WMc]) end.
    clear MUr WMr. rename MUr2 into MUr. rename WMr2 into WMr.
    lazymatch type of MUA with munch ?Wa ?ma ?mb =>
      assert (MUA2 : munch Wa ma mc) by (eapply munch_trans; [exact MUA | eapply munch_weaken; [| exact MUc]; unfold sub_fp; cbn [outside]; clear -CWF; intros q Hq; lia]);
      assert (WMA2 : wmono asegs ma mc) by (eapply wmono_trans; [exact WMA | exact WMc]) end.
    clear MUA WMA MUc WMc. rename MUA2 into MUA. rename WMA2 into WMA.
    apply (rng_fp_le _ _ _ _ FPLE2) in RIMG. apply (rng_fp_le _ _ _ _ FPLE2) in RSTK. apply (rng_fp_le _ _ _ _ FPLE2) in RCH.
    apply (rng_fp_le _ _ _ _ FPLE2) in RSCH. apply (rng_fp_le _ _ _ _ FPLE2) in RPA.
    iprefix.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x45c)))) with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x45c)) : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
    step.                                                      (* [comment removed for export] *)
    step. step.                                                (* [comment removed for export] *)
    step. zstep.                                               (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    (* [comment removed for export] *)
    lazymatch type of ZC with rw_cells _ ?mq _ _ =>
      change (fill_at mq (PA + 8 * nres) 131072 0) in ZC;
      destruct (fill_split mq (PA + 8 * nres) 8 (131072 - 8) 0 ZC ltac:(clear; lia) ltac:(clear; lia)) as [ZC8 ZCR] end.
    clear ZC. unfold fill_at in ZC8, ZCR.
    assert (RPS : rng RNG'' (PA + 8 * nres) 8) by (eapply rng_sub'; [exact RPC|]; clear; lia).
    eapply evtF_cut.
    { eapply (large_tail_spec RNG'' (bv_unsigned sp)); try eass_fast.
      all: try reflexivity.
      all: try (ub DAP; atop_facts; clear -Y CEIL LO SPR NSR NRB0 CWF PCE; lia). }
    cbv beta. intros ms9 PT. unfold large_tail_post in PT.
    destruct PT as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m9 & -> & MU9 & WM9 & MI9 & ST9 & ZH9 & INS9 & SRT9 & JST9 & JBS9 & MTX9 & JGL9 & PAS9).
    apply evtF_done. rewrite Z_to_bv_bv_unsigned.
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr9 : munch Wr ma m9) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MU9]; unfold sub_fp; cbn [outside]; clear -CWF; intros q Hq; lia]);
      assert (WMr9 : wmono asegs ma m9) by (eapply wmono_trans; [exact WMr | exact WM9]) end.
    clear MUr WMr. rename MUr9 into MUr. rename WMr9 into WMr.
    carry ZP MUr WMr ltac:(ub DAP; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF; dlia).
    carry ZU MUr WMr ltac:(ub DAP; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF; dlia).
    carry STATS MUr WMr ltac:(ub DAT; ub DPT; rewrite ?upd_length, ?LSJ; clear -Y Y0 SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF T0 T1 PA0 PA0a PA0b PA0c PA0d PA1 TIC; dlia).
    carry POST MUr WMr ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d ASD ASDa ASDb; dlia).   (* [comment removed for export] *)
    carry SHU MUr WMr ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP K0 ASD ASDa ASDb; Z.div_mod_to_equations; dlia).
    carry POST0 MUr WMr ltac:(rewrite SH5; ub MSM; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP SZ8 K0 ASD ASDa ASDb; Z.div_mod_to_equations; dlia).
    xport ZCR MU9 WM9 ltac:(ub DAP; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d PA1; dlia).
    assert (MUF : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                         ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
                         (PA + 8 * nres, PA + 8 * nres + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z m m9).
    { eapply munch_trans; [exact MUA|]. eapply munch_weaken; [| exact MU9]. unfold sub_fp. cbn [outside]. clear -MSB CWF. intros q Hq. lia. }
    assert (WMF : wmono asegs m m9) by (eapply wmono_trans; [exact WMA | exact WM9]).
    eapply (KONT2 a RNG'' m9); [exact HFR | reflexivity |].
    unfold large_post. cbv zeta. change (needed_size n) with size. change (sec_map_size n) with ms.
    split; [eapply fp_le_trans; [exact FPLE| exact FPLE2]|]. split; [exact BW2|]. split; [exact AAL|]. split; [exact AHI0|]. split; [atop_facts; exact ACE|].
    split; [eapply munch_weaken; [| exact MUF]; unfold sub_fp, AINSTANCE; cbn [outside]; clear -CWF; intros q Hq; lia|]. split; [exact WMF|]. split; [exact MI9|]. split; [exact ST9|].
    split. { apply (proj2 (rw_cells_app asegs m9 a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nres)] [CB _ _])).
             split; [exact ZH9|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact ZP. }
    split; [exact ZU|].
    split; [exact POST|]. split; [exact SHU|]. split; [unfold fill_at; rewrite <- SH5; exact POST0|].
    split; [exact RCH|]. split; [exact RSCH|].
    split; [exact INS9|]. split; [exact SRT9|]. split; [exact JST9|]. split; [exact JBS9|]. split; [exact MTX9|]. split; [exact JGL9|].
    split; [eexists; split; [exact STATS| rewrite !upd_length; exact LSJ]|].
    split; [exact PAS9|].
    split; [right; split; [reflexivity|]; split; [reflexivity|]; split; [exact ZCR| exact RPC]|].
    split; [clear -CWF; lia|].
    eapply (large_cells_frame ctx t PA m m9); [exact LC | exact MUF | exact WMF | exact CXI |].
    ub DAC. ub DPC. ub CT2. unfold AIMG_HI, AIMG_LO. clear -Y Y0 Y1 SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 PA0 PA0a PA0b PA0c PA0d PA1 SH1 SH2 MSB T0 T1 NSR NRB0 CWF CXI TIC CBND CBNDa CBNDb TBND TBNDa TBNDb.   (* [comment removed for export] *)
    repeat (apply Forall_cons; [cbn [fst snd]; first [right; lia | left; lia] |]). apply Forall_nil.
  - (* [comment removed for export] *)
    assert (ECW0 : CW = 0) by (ub ECW; destruct (Z.eqb_spec nsec nres) as [E|E]; [exfalso; exact (KQ E) | exact Y]).
    clear CWF. assert (CWF : CW = 0 /\ nres <= 1048576) by (split; [exact ECW0| exact NRB0]).
    specialize (JSL2 ltac:(clear -KQ NSR; lia)).
    xport JSL2 MUq WMq ltac:(ub DAP; clear -Y SPR CEIL LO NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d PA1 AHI AHIa AHIb AHIc AHId ACE MSB KQ; dlia). clear MUq WMq.
    assert (RPS : rng RNG' (PA + 8 * nsec) 8) by (eapply rng_sub'; [exact RPA|]; clear -KQ NSR; lia).
    eapply evtF_cut.
    { eapply (large_tail_spec RNG' (bv_unsigned sp)); try eass_fast.
      all: try reflexivity.
      all: try (ub DAP; clear -Y CEIL LO SPR NSR NRB0 CWF KQ; lia). }
    cbv beta. intros ms9 PT. unfold large_tail_post in PT.
    destruct PT as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m9 & -> & MU9 & WM9 & MI9 & ST9 & ZH9 & INS9 & SRT9 & JST9 & JBS9 & MTX9 & JGL9 & PAS9).
    apply evtF_done. rewrite Z_to_bv_bv_unsigned.
    (* [comment removed for export] *)
    lazymatch type of MUr with munch ?Wr ?ma ?mb =>
      assert (MUr9 : munch Wr ma m9) by (eapply munch_trans; [exact MUr | eapply munch_weaken; [| exact MU9]; unfold sub_fp; cbn [outside]; clear -CWF; intros q Hq; lia]);
      assert (WMr9 : wmono asegs ma m9) by (eapply wmono_trans; [exact WMr | exact WM9]) end.
    clear MUr WMr. rename MUr9 into MUr. rename WMr9 into WMr.
    carry ZP MUr WMr ltac:(ub DAP; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF; dlia).
    carry ZU MUr WMr ltac:(ub DAP; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF; dlia).
    carry STATS MUr WMr ltac:(ub DAT; ub DPT; rewrite ?upd_length, ?LSJ; clear -Y Y0 SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB NSR NRB0 CWF T0 T1 PA0 PA0a PA0b PA0c PA0d PA1 TIC; dlia).
    carry POST MUr WMr ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d ASD ASDa ASDb; dlia).   (* [comment removed for export] *)
    carry SHU MUr WMr ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP K0 ASD ASDa ASDb; Z.div_mod_to_equations; dlia).
    carry POST0 MUr WMr ltac:(rewrite SH5; ub MSM; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 NSR NRB0 CWF PA0 PA0a PA0b PA0c PA0d SZP SZ8 K0 ASD ASDa ASDb; Z.div_mod_to_equations; dlia).
    assert (MUF : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                         ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
                         (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z m m9).
    { eapply munch_trans; [exact MUA|]. eapply munch_weaken; [| exact MU9]. unfold sub_fp. cbn [outside]. clear -MSB CWF. intros q Hq. lia. }
    assert (WMF : wmono asegs m m9) by (eapply wmono_trans; [exact WMA | exact WM9]).
    eapply (KONT1 a RNG' m9); [exact HFR | exact KQ |].
    unfold large_post. cbv zeta. change (needed_size n) with size. change (sec_map_size n) with ms.
    split; [exact FPLE|]. split; [exact BW|]. split; [exact AAL|]. split; [exact AHI0|]. split; [atop_facts; exact ACE|].
    split; [eapply munch_weaken; [| exact MUF]; unfold sub_fp, AINSTANCE; cbn [outside]; clear -CWF; intros q Hq; lia|]. split; [exact WMF|]. split; [exact MI9|]. split; [exact ST9|].
    split. { apply (proj2 (rw_cells_app asegs m9 a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec)] [CB _ _])).
             split; [exact ZH9|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact ZP. }
    split; [exact ZU|].
    split; [exact POST|]. split; [exact SHU|]. split; [unfold fill_at; rewrite <- SH5; exact POST0|].
    split; [exact RCH|]. split; [exact RSCH|].
    split; [exact INS9|]. split; [exact SRT9|]. split; [exact JST9|]. split; [exact JBS9|]. split; [exact MTX9|]. split; [exact JGL9|].
    split; [eexists; split; [exact STATS| rewrite !upd_length; exact LSJ]|].
    split; [exact PAS9|].
    split; [left; split; [exact KQ| reflexivity]|].
    split; [exact NRB0|].
    eapply (large_cells_frame ctx t PA m m9); [exact LC | exact MUF | exact WMF | exact CXI |].
    ub DAC. ub DPC. ub CT2. unfold AIMG_HI, AIMG_LO. clear -Y Y0 Y1 SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 PA0 PA0a PA0b PA0c PA0d PA1 SH1 SH2 MSB T0 T1 NSR NRB0 CWF CXI TIC CBND CBNDa CBNDb TBND TBNDa TBNDb.   (* [comment removed for export] *)
    repeat (apply Forall_cons; [cbn [fst snd]; first [right; lia | left; lia] |]). apply Forall_nil.
  Unshelve. all: try (apply ref_ro_addr_false; right; lia).
Qed.

Lemma large_spec : forall RNG {R} (K : Z -> itree node (exc R)) (K2 : Z -> Z -> itree node (exc R))
    (Q : R -> footprint -> machine_state -> Prop) (FRESH : Z -> bool)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n ctx t PA nres nsec lo : Z) (sj : list word) (sorted : Z) (jstats jbsl jglob jslot : list byte),
  let size := needed_size n in let ms := sec_map_size n in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LARGE_STACK ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x40)) -> a1 = Z_to_bv 64 (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2b0)) ->      (* [comment removed for export] *) a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  1 <= n <= AREQMAX -> is_primary n = false ->
  large_cells ctx t PA m ->
  (* [comment removed for export] *)
  sclr ctx 65536 -> ctx + 4096 <= ATOP -> sclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  u64arr asegs m (t + 2800) sj -> length sj = 46%nat ->
  (* [comment removed for export] *)
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 nsec)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 sorted)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob] ->
  (* [comment removed for export] *)
  ablk PA (PA + 8388608) -> PA + 8388608 <= ATOP -> PA mod 4096 = 0 ->      (* [comment removed for export] *)
  0 <= nsec <= nres -> nres mod 16384 = 0 -> nres <= 1048576 ->
  (nsec < nres -> rw_cells asegs m (PA + 8 * nsec) [CB 8 jslot]) ->
  (PA + 8388608 <= t \/ t + 4096 <= PA) -> (PA + 8388608 <= ctx \/ ctx + 4096 <= PA) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG PA (8 * nres) ->
  AIMG_HI <= ctx -> iclr t 4096 ->      (* [comment removed for export] *)
  (* [comment removed for export] *)
  (forall a, FRESH a = true ->
        ablk a (a + ms)
     /\ (a + ms <= t \/ t + 4096 <= a) /\ (a + ms <= ctx \/ ctx + 4096 <= a) /\ (a + ms <= PA \/ PA + 8388608 <= a)
     /\ fill_at m (shad a) (ms / 8) 0) ->
  (* [comment removed for export] *)
  (forall a RNG' ms', FRESH a = false -> 0 < a -> a mod 4096 = 0 -> a + ms <= ATOP -> fp_le RNG RNG' ->
      implS asegs RNG' (K a) (epostF Q) ms') ->
  (* [comment removed for export] *)
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> nsec <> nres -> large_post RNG sp a n ctx t PA nres nsec nres lo m RNG' m' ->
      implS asegs RNG' (K a) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  (* [comment removed for export] *)
  (forall a, FRESH a = true -> nsec = nres -> nres + 16384 <= 1048576 ->
      K a = ebind (enode (NMmap (PA + 8 * nres) 131072 3 50) (adec_mmap ATOP 131072 3)) (K2 a)) ->
  (* [comment removed for export] *)
  (forall a RNG' ms', FRESH a = true -> nsec = nres -> 1048576 < nres + 16384 -> implS asegs RNG' (K a) (epostF Q) ms') ->
  (forall a r RNG' ms', r <> PA + 8 * nres -> 0 < r -> r + 131072 <= ATOP -> implS asegs RNG' (K2 a r) (epostF Q) ms') ->
  (forall a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      FRESH a = true -> nsec = nres -> large_post RNG sp a n ctx t PA nres nsec (nres + 16384) lo m RNG' m' ->
      implS asegs RNG' (K2 a (PA + 8 * nres)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (ebind (enode (NMmap 0 ms 3 34) (adec_mmap ATOP ms 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 large_entry) fc None m (seg_rom asegs)).
Proof.
  intros until jslot. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> N PRIM LC CX0 CX1 T0 T1 CT2 STATS LSJ INS SRT JST JBS MTX JGL
         PA0 PA1 PAL NSR NRM NRB0 JSL DPT DPC RIMG RSTK RCTX RT RPA CXI TIC FROK UNR KONT1 SHAPE2 UNR3 UNR2 KONT2. band_lin.   (* [comment removed for export] *)
  pose proof PA0 as PA00. clear PA0. destruct (ablk_int _ _ PA00) as (kP & PA0 & PA0a & PA0b & PA0c & PA0d).   (* [comment removed for export] *)
  pose proof (sec_facts n N PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB).
  unfold AIMG_HI, AREQMAX, large_entry in *.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  set (size := needed_size n) in *. set (ms := sec_map_size n) in *.
  (* [comment removed for export] *)
  box STATS. box INS. box SRT. box JST. box JBS. box MTX. box JGL.
  (* [comment removed for export] *)
  assert (MS4 : exists q, ms = 4096 * q) by (exists (ms / 4096); clear -MSM MSB; Z.div_mod_to_equations; lia).
  clear RSE. box MSE. box RSM. box MSM. box NRM. box PAL. box CT2. box DPT. box DPC.
  (* [comment removed for export] *)
  iprefix.
  carve_frame 96%nat ST.
  step. step. step. step. step. step. step. step. step. step. step. step.                                                  (* [comment removed for export] *)
  assert (HWL : Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv)) \/ ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x58)) <= fst iv /\ snd iv <= (addr! (AddrAU.d__ZL11ioctl_table + 0x1908))))
                       [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp)]%Z)
    by (apply Forall_cons; [cbn; left; unfold AIMG_HI, AIMG_LO; clear -SPR CEIL LO CX1 CXI; lia | apply Forall_nil]).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (large_cells_frame ctx t PA m mm _ LC MU WM ltac:(exact CXI) HWL) as LC1 end.
  destruct LC1 as (RC & PC & GNM & NAME & TI & TK & T88 & TSD & CT & I64). unfold ATP88, ATSD in *.
  step. zstep. zstep. step. if_lit.                            (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  zstep. zstep. step. if_lit.                                  (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  zstep. zstep. zstep. zstep.                                  (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (ms - 4096)) ltac:(rewrite land_align4096 by (clear -MSB MSR; lia); f_equal; unbox MSE; rewrite MSE; clear -MSB; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.                           (* [comment removed for export] *)
  change (Z.land ((0 - Z.b2z (4096 <? 8)) mod 18446744073709551616) 8) with 0.
  setreg 18 (Z_to_bv 64 ms) ltac:(f_equal; clear; lia).
  step. if_cases K0; zify_cond K0. 2: { exfalso. clear -K0 MSR MSB NSE RSR N. subst size. lia. }   (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  (* [comment removed for export] *)
  apply evtF_done.
  lazymatch goal with |- implS _ _ _ _ (MS _ _ _ _ _ ?mm _) =>
  eapply (mmapz_spec RNG K Q FRESH _ _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mm ms lo) end.
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite unsigned_lit by (clear -SPR CEIL LO; lia); exact ST
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => exact RC
       | |- rng _ AddrAU.img_lo _ => exact RIMG
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => unboxed MSM
       | |- bv_unsigned _ <> 0 => rewrite unsigned_lit by (clear; lia); clear; lia
       | |- rng _ _ (_ - _) => rewrite unsigned_lit by (clear -SPR CEIL LO; lia); eapply rng_sub'; [exact RSTK|]; clear -SPR CEIL LO; lia
       end.
  all: try (atop_facts; rewrite ?unsigned_lit by (clear -SPR CEIL LO; lia); clear -SPR CEIL LO MSB; lia).
  { (* [comment removed for export] *)
    intros a HFR A0 ACE. destruct (FROK a HFR) as (AH & _). unfold ablk, KLS, AIMG_HI in *.  (* [comment removed for export] *) rewrite unsigned_lit by (clear -SPR CEIL LO; lia). clear -AH ACE CEIL LO SPR. lia. }
  { (* [comment removed for export] *)
    intros a RNG' ms' HFR A0 AAL ACE LE. eapply UNR; eass_fast. }
  (* [comment removed for export] *)
  intros a RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HFR PO.
  destruct PO as (FPLE & BW & AAL & A0 & ACE & MU2 & WM2 & MI2 & ST2 & ZCH & RCH & RSCH & RC2).
  destruct (FROK a HFR) as (AHI & DAT & DAC & DAP & SH0). box DAT. box DAC. box DAP.
  pose proof AHI as AHI0. clear AHI. destruct (ablk_int _ _ AHI0) as (kA & AHI & AHIa & AHIb & AHIc & AHId).   (* [comment removed for export] *)
  rewrite unsigned_lit in MU2, ST2 by (clear -SPR CEIL LO; lia).
  (* [comment removed for export] *)
  destruct (Z_lt_le_dec nsec 1048576) as [NSB|NSB].
  2: { eapply UNR3; [exact HFR | clear -NSB NSR NRB0; lia | clear -NSB NSR NRB0; lia]. }
  (* [comment removed for export] *)
  set (CW := if nsec =? nres then 131072 else 0).
  assert (ECW : CW = (if nsec =? nres then 131072 else 0)) by reflexivity.
  assert (CWF : 0 <= CW <= 131072 /\ 8 * nres + CW <= 8388608).
  { rewrite ECW. ub NRM. destruct (Z.eqb_spec nsec nres) as [E|E]; clear -NSB NSR NRB0 Y E; Z.div_mod_to_equations; lia. }
  clearbody CW. box ECW.
  atop_facts.
  assert (SZ8 : size mod 8 = 0) by (rewrite NSE; ub RSM; clear -Y; Z.div_mod_to_equations; lia).
  assert (SZP : 0 < size) by (rewrite NSE; clear -RSR N; lia).
  assert (SHR : (addr! (AddrAU.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 0x10007fff8000 /\ shlen ms = ms / 8 /\ shlen 4096 = 512
                /\ shad (a + 4096 + size) = shad a + 512 + size / 8 /\ shlen (ms - 4096 - size) = ms / 8 - 512 - size / 8).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2^3) with 8. ub MSM. clear -AHI AHIa AHIb AHIc AHId ACE MSB AAL SZ8 K0 Y. Z.div_mod_to_equations. lia. }
  destruct SHR as (SH1 & SH2 & SH3 & SH4 & SH5 & SH6). rewrite SH3 in RSCH.
  destruct (ablk_shad_int _ _ AHI0 ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSB; lia)) as (kS & ASD & ASDa & ASDb & _ & _).   (* [comment removed for export] *)
  destruct (sclr_int _ _ T0 ltac:(clear -TIC; lia) ltac:(clear -T1; lia)) as (kT & TBND & TBNDa & TBNDb). destruct (sclr_int _ _ CX0 ltac:(clear -CXI; lia) ltac:(clear -CX1; lia)) as (kC & CBND & CBNDa & CBNDb).   (* [comment removed for export] *)
  (* [comment removed for export] *)
  assert (MU02 : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp + -96); (a, a + ms)]%Z m0 m2)
    by (eapply munch_weaken; [| exact MU2]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia).
  assert (MUA : munch [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms)]%Z m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU] | eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia. }
  assert (WMA : wmono asegs m m2) by (eapply wmono_trans; [exact WM | exact WM2]).
  clear MU WM MU2.
  xport FR MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  xport I64 MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  xport GNM MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia). xport NAME MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  xport TI MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia). xport TK MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  xport T88 MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia). xport TSD MU02 WM2 ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  xport CT MU02 WM2 ltac:(ub DAC; clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE CX0 CX1 Y CXI; dlia).
  assert (PC2 : poison_cells m2).
  { eapply poison_cells_frame; [exact PC | exact MU02 | exact WM2 |]. unfold AIMG_HI.
    apply Forall_cons; [cbn; clear -SPR CEIL LO; lia|]. apply Forall_cons; [cbn; clear -AHI AHIa AHIb AHIc AHId; lia| apply Forall_nil]. }
  clear PC RC ST.
  unfold fill_at in SH0. xport SH0 MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE SH1 SH2 MSB; dlia).
  unbox STATS. xport STATS MUA WMA ltac:(ub DAT; rewrite LSJ; clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE T0 T1 Y TIC; dlia).
  unbox INS. xport INS MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  unbox SRT. xport SRT MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  unbox JST. xport JST MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  unbox JBS. xport JBS MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  unbox MTX. xport MTX MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  unbox JGL. xport JGL MUA WMA ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE; dlia).
  assert (JSL2 : nsec < nres -> rw_cells asegs m2 (PA + 8 * nsec) [CB 8 jslot]).
  { intros LT. specialize (JSL LT). xport JSL MUA WMA ltac:(ub DAP; clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT Y; dlia). exact JSL. }
  clear JSL.
  (* [comment removed for export] *)
  change (rw_cells asegs m2 (shad a) [CB (Z.to_nat (ms / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (ms / 8)))]) with (fill_at m2 (shad a) (ms / 8) 0) in SH0.
  destruct (fill_split m2 (shad a) 512 (ms / 8 - 512) 0 ltac:(replace (512 + (ms / 8 - 512)) with (ms / 8) by (clear; lia); exact SH0) ltac:(clear; lia) ltac:(clear -MSB; Z.div_mod_to_equations; lia))
    as [SHH SHR0].
  destruct (fill_split m2 (shad a + 512) (size / 8) (ms / 8 - 512 - size / 8) 0 ltac:(replace (size / 8 + (ms / 8 - 512 - size / 8)) with (ms / 8 - 512) by (clear; lia); exact SHR0)
              ltac:(clear -SZP; Z.div_mod_to_equations; lia) ltac:(ub MSM; clear -MSB K0 SZ8 Y MSR; Z.div_mod_to_equations; lia))
    as [SHU SHT]. clear SHR0.
  clear SH0.
  (* [comment removed for export] *)
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RPA.
  iprefix.
  replace (ret_pc (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0xbc)))) with (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0xbc)) : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
  step. if_cases K1; zify_cond K1. { exfalso. clear -K1 A0 ACE. lia. }          (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  zstep. zstep.                                                (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; rewrite (Z.land_comm 4095 a); change 4095 with (Z.ones 12); rewrite Z.land_ones by (clear -A0; lia); change (2^12) with 4096; symmetry; exact AAL).
  step. if_lit.                                                (* [comment removed for export] *)
  zstep. zstep. zstep.                                         (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 0) ltac:(f_equal; change 7 with (Z.ones 3); rewrite Z.land_ones by (clear -A0; lia); change (2^3) with 8; clear -AAL A0; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep.                           (* [comment removed for export] *)
  change ((Z.b2z (0 <? 1) + -1) mod 18446744073709551616) with 0. change (Z.land 0 8) with 0.
  setreg 25 (Z_to_bv 64 (a + 4096)) ltac:(f_equal; clear; lia).
  zstep. zstep. zstep. zstep.                                  (* [comment removed for export] *)
  setreg 23 (Z_to_bv 64 (a + 4096 + size))
    ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (clear -A0 ACE K0 SZP; lia);
          change (2^3) with 8; clear -AAL SZ8 A0; Z.div_mod_to_equations; lia).
  setreg 10 (Z_to_bv 64 (a + 4096))
    ltac:(f_equal; change 18446744073709551608 with (2^64 - 2^3); rewrite land_align_down by (clear -A0 ACE K0 MSB; lia);
          change (2^3) with 8; clear -AAL A0; Z.div_mod_to_equations; lia).
  zstep. step. step.                                           (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 4096) ltac:(f_equal; clear; lia).
  (* [comment removed for export] *)
  clear MU02.
  apply (munch_weaken _ [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8);
                          ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
                          (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z) in MUA.
  2: { unfold sub_fp. cbn [outside]. clear. intros q Hq. tauto. }
  (* [comment removed for export] *)
  unfold fill_at in SHH, SHU, SHT.
  pose proof PC2 as PCx. destruct PCx as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof RC2 as RCx. destruct RCx as (Q1 & Q2 & Q3 & Q4 & Q5). clear PC2 RC2 Q3.
  Local Ltac pcells := unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end); assumption.
  (* [comment removed for export] *)
  assert (RSH1 : rng RNG' (shad a) 512) by (eapply rng_sub'; [exact RSCH|]; clear -MSB; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(bv_unsigned sp + -96 - 64, bv_unsigned sp + -96); (shad a, shad a + 512)]%Z m2) as MUS. pose proof (wmono_refl asegs m2) as WMS.
  step. call_sp_box (poison_shadow_spec_k RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a 4096 512 250 lo) SHH.   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => pcells
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHH
       | |- rng _ (shad _) _ => exact RSH1
       | |- rng _ AddrAU.img_lo _ => exact RIMG
       | |- shlen _ = _ => exact SH4
       | |- rng _ _ _ => solve_rng
       end.
  all: try (eapply ablk_sub; [exact AHI0 | clear; lia | clear -MSB; lia]).
  all: try (atop_facts; clear -AAL A0 AHI AHIa AHIb AHIc AHId ACE MSB SPR CEIL LO; first [lia | Z.div_mod_to_equations; lia]).
  (*             (speed,      follow-up): the facts box_mem hid from post_call, carried over the          MUS / WMS. *)
  pose proof atop_range as ATR.
  assert (D8 : 0 <= size / 8 /\ 512 + size / 8 <= ms / 8) by (clear - MSR SZP; Z.div_mod_to_equations; lia).
  carry_lits MUS WMS ltac:(clear - ATR CEIL LO SH1; dlia).
  carry SHT MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 D8; dlia).
  carry SHU MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 D8; dlia).
  carry ZCH MUS WMS ltac:(clear - ATR CEIL LO ASD ASDa ASDb D8 ACE; dlia).
  carry CT MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 D8 CX1 CBND CBNDa CBNDb; dlia).
  carry FR MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 D8; dlia).
  carry STATS MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 D8 T1 TBND TBNDa TBNDb LSJ; dlia).
  carry_munch MUA MUS ltac:(clear - D8; lia).
  drop_boxed_stk MUS. no_boxed MUS. clear ATR D8.
  lazymatch goal with M : munch _ m2 ?mm, W : wmono asegs m2 _ |- _ =>
    assert (JSL3 : nsec < nres -> rw_cells asegs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT SH1 SH2 MSB; dlia); exact JSL2);
    clear JSL2 M W; rename JSL3 into JSL2 end.
  (* [comment removed for export] *)
  zstep. step. step.                                           (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (ms - 4096 - size)) ltac:(f_equal; clear; lia).
  assert (RSH2 : rng RNG' (shad (a + 4096 + size)) (ms / 8 - 512 - size / 8))
    by (rewrite SH5; eapply rng_sub'; [exact RSCH|]; ub MSM; clear -MSB MSR SZP SZ8 K0 Y; Z.div_mod_to_equations; lia).
  rewrite <- SH5 in SHT.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(bv_unsigned sp + -96 - 64, bv_unsigned sp + -96); (shad (a + 4096 + size), shad (a + 4096 + size) + (ms / 8 - 512 - size / 8))]%Z mm) as MUS;
    pose proof (wmono_refl asegs mm) as WMS end.
  step. call_sp_box (poison_shadow_spec0_k RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (a + 4096 + size) (ms - 4096 - size) (ms / 8 - 512 - size / 8) 250 lo) SHT.   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => pcells
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHT
       | |- rng _ (shad _) _ => exact RSH2
       | |- rng _ AddrAU.img_lo _ => exact RIMG
       | |- shlen _ = _ => exact SH6
       | |- rng _ _ _ => solve_rng
       end.
  all: try (eapply ablk_sub; [exact AHI0 | clear -SZP; lia | clear; lia]).   (* [comment removed for export] *)
  all: try (atop_facts; ub MSM; clear -AAL A0 AHI AHIa AHIb AHIc AHId ACE MSB MSR SPR CEIL LO SZ8 SZP K0 Y; first [lia | Z.div_mod_to_equations; lia]).
  (*             (speed,      follow-up): as after the first call. *)
  pose proof atop_range as ATR.
  assert (D8 : 0 <= size / 8 /\ 512 + size / 8 <= ms / 8) by (clear - MSR SZP; Z.div_mod_to_equations; lia).
  carry_lits MUS WMS ltac:(clear - ATR CEIL LO SH1 SH5 D8; dlia).
  carry POST MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 SH5 D8; dlia).
  carry SHU MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 SH5 D8; dlia).
  carry ZCH MUS WMS ltac:(clear - ATR CEIL LO SH5 ASD ASDa ASDb D8 ACE; dlia).
  carry CT MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 SH5 D8 CX1 CBND CBNDa CBNDb; dlia).
  carry FR MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 SH5 D8; dlia).
  carry STATS MUS WMS ltac:(clear - ATR CEIL LO SH1 SH2 SH5 D8 T1 TBND TBNDa TBNDb LSJ; dlia).
  carry_munch MUA MUS ltac:(clear - D8 SH5; lia).
  drop_boxed_stk MUS. no_boxed MUS. clear ATR D8.
  lazymatch goal with M : munch [_; _] ?mo ?mm, W : wmono asegs ?mo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells asegs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(ub MSM; clear -SPR CEIL LO AHI AHIa AHIb AHIc AHId ACE PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT SH1 SH2 SH5 MSB MSR SZP SZ8 K0 Y; Z.div_mod_to_equations; dlia); exact JSL2);
    clear JSL2 M W; rename JSL3 into JSL2 end.
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(bv_unsigned sp + -96 - 32, bv_unsigned sp + -96)]%Z mm) as MUS; pose proof (wmono_refl asegs mm) as WMS end.
  pose proof CT as CT0. box CT0. box ZCH. box POST. box POST0. box SHU.   (* [comment removed for export] *)
  step. call_sp (thread_stats_spec RNG' ctx t lo).   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eass_fast
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ AddrAU.img_lo _ => exact RIMG
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; clear -CEIL LO CX0 CX1 T0 T1 SPR CXI TIC; lia).
  lazymatch goal with M : munch _ ?mo ?mm, W : wmono asegs ?mo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (JSL3 : nsec < nres -> rw_cells asegs mm (PA + 8 * nsec) [CB 8 jslot])
      by (intros LT; specialize (JSL2 LT); xport JSL2 M W ltac:(clear -SPR CEIL LO PA0 PA0a PA0b PA0c PA0d PA1 NSR NRB0 CWF LT; dlia); exact JSL2);
    clear JSL2; rename JSL3 into JSL2;
    (* [comment removed for export] *)
    apply (munch_weaken _ [(bv_unsigned sp + -96 - 32, bv_unsigned sp + -96); (t + 2872, t + 2888)]%Z) in M;
    [ rename M into MUS2; rename W into WMS2 | unfold sub_fp; cbn [outside]; clear; intros q Hq; tauto ] end.
  clear CT.
  (* [comment removed for export] *)
  snapshot [(t + 2872, t + 2888); (a, a + 32); ((addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrAU.d__ZN6__asanL8instanceE + 0x2ac)))]%Z MUz WMz.
  aload STATS 9 (t + 2800 + 72).                               (* [comment removed for export] *)
  aload STATS 10 (t + 2800 + 80).                              (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  setreg 14 (Z_to_bv 64 0) ltac:(f_equal; change 7 with (Z.ones 3); rewrite Z.land_ones by (clear -A0; lia); change (2^3) with 8; clear -AAL A0; Z.div_mod_to_equations; lia).
  zstep. zstep.                                                (* [comment removed for export] *)
  astore STATS 9.                                              (* [comment removed for export] *)
  astore STATS 10.                                             (* [comment removed for export] *)
  carry ZCH MUS2 WMS2 ltac:(ub DAT; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB T1 TIC; dlia).
  carry POST MUS2 WMS2 ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB SH1 SH2 SH4 T1 TBND TBNDa TBNDb; dlia).   (* [comment removed for export] *)
  carry SHU MUS2 WMS2 ltac:(clear -SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 SZP K0 T1 TBND TBNDa TBNDb; Z.div_mod_to_equations; dlia).
  carry POST0 MUS2 WMS2 ltac:(rewrite SH5; ub MSM; clear -Y SPR CEIL LO ACE AHI AHIa AHIb AHIc AHId MSB MSR SH1 SH2 SH4 SZP SZ8 K0 T1 TBND TBNDa TBNDb; Z.div_mod_to_equations; dlia).
  clear MUS2 WMS2.
  step. if_lit.                                                (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  zstep. zstep.                                                (* [comment removed for export] *)
  setreg 12 (Z_to_bv 64 0) ltac:(f_equal; try rewrite (Z.land_comm 4095); change 4095 with (Z.ones 12); rewrite Z.land_ones by (clear -A0; lia); change (2^12) with 4096; clear -AAL A0; Z.div_mod_to_equations; lia).
  step. if_lit.                                                (* [comment removed for export] *)
  assert (PCB : poison_cells m3) by exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 P7)))))).
  clear P1 P2 P3 P4 P5 P6 P7.
  exact (large_spec_tail RNG R K K2 Q FRESH ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n ctx t PA nres nsec lo sj sorted jstats jbsl jglob jslot CEIL LO m0 MI TP N PRIM LC CX0 CX1 T0 T1 CT2 m2 x14 x30 x32 LSJ m3 INS SRT JST JBS MTX JGL PA1 PAL NSR NRM NRB0 DPT DPC RNG' RIMG RSTK RCTX RT RPA CXI TIC FROK UNR KONT1 SHAPE2 UNR3 UNR2 KONT2 PA00 kP PA0 PA0a PA0b PA0c PA0d NB RZ RSR RSM NSE MSE MSR MSM MSB SPR MS4 junk FR HWL GNM NAME TI TK T88 TSD I64 K0 a t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HFR FPLE BW AAL A0 ACE WM2 ZCH RCH RSCH DAT DAC DAP AHI0 kA AHI AHIa AHIb AHIc AHId NSB CW ECW CWF SZ8 SZP SH1 SH2 SH3 SH4 SH5 SH6 kS ASD ASDa ASDb kT TBND TBNDa TBNDb kC CBND CBNDa CBNDb MUA WMA SHU K1 PCB Q1 Q2 Q4 Q5 RSH1 x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 POST RSH2 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 POST0 CT0 x31 MI0 POST1 JSL2 MUz WMz STATS).
Qed.
End CANSEC2.
