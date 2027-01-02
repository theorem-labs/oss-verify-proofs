(*                               (                     ,           's W8-mallocS bundle,                           ; api r2 ASan):
   D17b/DUA/Tr2/AsanW/F_alarge.v =           's               +              of the 11-15         D17b/AsanW/F_alarge.v (replay 0),
   names and statements kept (relabelled). r2 fixes (tools in                              ):
   - data-address sums wrapped in addr! (               the steppers match cell addresses as literals);
   - image words relabel left unmapped named by symbol + offset (          +                       .got slots as AddrA.sec_got_lo + offset, the r2 .got being the 11-15 .got moved as a block; TLS and .rodata words);
   - pc-sum patterns bound as ?pcq and compared by constr_eq with the vm_compute value (           );
   - rng_aimg patterns written as rng _ AddrA.img_lo _ (             );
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import MM_syscalls StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ASecSlog. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import RT_stubs. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_memset. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_apoison0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_aalloc3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_acache3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_ammap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import F_ammapz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_alarge () := KReplay.lz_vm "#$4tI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib5Frame3ivlC=!sgT4D17b3DUA3Tr25AsanW8F_alarge7CANSEC2;!s4$_cells!tr`5munch!siawmonoC<!u_g4AImg5asegsC56Stdlib6ZArith6BinInt1Z2le!t;i5ABase7AIMG_HI!xy,5Lists7ListDef6Forall!yB?prod!sF45Logic2or!s@:3and00C!s{;3snd!u]uLO!t?=fst!w:<3add!}l>Z!}GI1!uGi7F_ammap:rmap!{j&!t#h9F_apoison<!s,%!|o`4Step8rw!sk%K!#3p@2I!}9ZCells4cell00K!sje1C!#7e?7Z_to_bv!uDB1!tXf4!sjf2!zr@1!|no5ATP88!sxo4ATSD!#3[8eq!#3@=8list_ind!#7|_=disjoint_fromK!tU74True01K!#5n@1C!sb76eq_indI!s~=!#6485False!ut4!sC%9!sC$!uq$!sE77f_equal!sC88!t_%_r!ua83and01I4!#5u%9micromega:ZM!s1';!#62$!w/$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!wZ<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol!y^/!}b63!se66VarMap1t!sDB2!sD@!xD7!sD,!x675Tauto8GFormula08I!uzC7!sQ'0C!su;5eK!{v5!|Z-uni!t\?4kind!wT8!t|36!sJF5!sJF4K!ulL1!xj>5PExpr!{jF3Op2!xW8!sp2!#4>=!vb$!t[F3!si<!#JW&!t}J1!x]<8B!v;&!sH6!|z-CZ!sT$Checker_sound!#4O72eq01!yT=bool!#N6-!sF81!tZA=!tZ0!sR6!|D&4f!#9rbB!#Ak&_transpor!#Ep<6of_nat!zoF3C!#?7^:!t_%size!snV4LibA5ExecF9footprintC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uv=modulo!tba3rng!#@Ih8ASecSlog:slog_fact!#Hkmcache35cb_sm!#P-=!#L6=pow!t]s6cb_clz!wHa4evtFI!y#:?!s<2>!y7$!sE+=machine_stat!#Ao:2ex!#Wu[6MState2MS!#X^`mkR!sgZ8PropExec7seg_rom!w4a=evtF_step_accK!}>H4tree02!sSO1!#9>C1!~6=shiftr!#NM@;bv_unsignedC!yS[emory_access!z@Z>!z@'result00!{0[!tT%_repor!#_eX!xT%StepF<lift!ta&F!v=ZCinterp_eff!vA&es!#7^@3Sem4exe!ymB5Instr5instr09!sRHaluop07K!#e7C!#TsAD!#Ts%_obligation_1K!uKEcor!{:$!y9h!sn[!y921!#3Wb6v_srli!vPA6bv_add!#6=`;lit_add_lit!yYE5alu64!#>aH4zext!v#c8alu!v%&!w_Y!#6M&!|2%!}p`9stepF_gen!t[Z:fetch_word!#FsA2!t0Z8is_ecallI!~EM0!x=BDecodeC:d!s-$_any!u3,!#hc81!#;N`6acc_in!yQc5v_lui!#:iAl!|qA9bv_!#:g@!{Z2sext!syEconca!|&d5b!uW$!#:+`sf_!#?]'!#8jM!#58[!tD$ast8sf_congT!u|c4v_or!#H%<lor!t0Z7ZBridgeBinr64!#@`'_lit!sxb9zr_!#B#%!soa6zr_lit!#UMH5!#VaD7!#>0M9!#;&calu_or!z3N:!tAc7v_addiw!}XA8bv_swrap!#;VH32!vTN1!szFlow32!uadw!ua%!v}N;!zLg!|}\!#A2/lli!vsN3!#?Lhlli!#9je!#Bp\4StepF!#3n'!#G6&add_r!sy_D!sy7!yvdalu!sng6v_xor!#==<4lxo!#P~A7bv_wrap!yHN6!yHhxori!|nN8!tCV!#`1-evtF_done!#eB9x01".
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
Definition large_entry := AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm.
End CANSEC1.
Notation LARGE_STACK := 496 (only parsing).   (* [comment removed for export] *)   (* [comment removed for export] *)

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
(* [comment removed for export] *)
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrA.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrA.img_lo + k * 18446744073709551616 /\ AddrA.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
(* [comment removed for export] *)
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ (addr! (AddrA.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Definition large_cells (ctx t PA : Z) (m : amem) : Prop :=
     rmap_cells m /\ poison_cells m
  /\ rw_cells asegs m (addr! (AddrA.sec_got_lo + 0x48)) [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer22SecondaryAllocatorNameE)] /\ rw_cells asegs m AddrA.d__ZN11__sanitizer22SecondaryAllocatorNameE [C8 (Z_to_bv 64 (addr! (AddrA.sec_rodata_lo + 0x9193)))]
  /\ rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)]
  /\ rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)]
  /\ rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)].      (* [comment removed for export] *)

Lemma large_cells_frame : forall ctx t PA m m' W, large_cells ctx t PA m -> munch W m m' -> wmono asegs m m' ->
  AIMG_HI <= ctx ->
  Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv))      (* [comment removed for export] *)
                    \/ ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x58)) <= fst iv /\ snd iv <= (addr! (AddrA.d__ZL11ioctl_table + 0x1908)))) W -> large_cells ctx t PA m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_alarge ()) [] "#'3&p%1p%2p%3p%4p%5p%6p'2g0000S10Q!s%$g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17!s7%8O1S19O1g002YQ11Q12Q!sG%:O1O1pB1!tB$;Q1;g003;S1<g003[S1=!s[$4\S1>f5f4f3f2O4g006?f1!s3$3g007Bg008ES1?f4f3!s9$9VS1@g00:2S1Af8O2g00;FS1Bg00;gS1C!uU%O2S1DQ1Dg00<GS1Eg00<aS1FQ1EQ!sf$=<S1G!sR%f0O3S1Hg00=YO2Q1@Q1Ag00>mS1I!sH/JO2O2!sg%Q!sU$?JS1Kf:g00?gS1L!vS/@ES1MQ1MQ15O1!s$,S1NO2S1O!t5&Kf:Q!s^-!s%'M!s+$!w:&P!sf1QO2Q!tX%O2Q1F!sm$L!se4M!sk'M!s8-3!s>7!t4&RO1S1SO1S1T!s7%U!tE/O1S1V!s73W!tV$!v'%!u<73!t@:!s>+S!sn%X!s,%Y!t-1!t:1ZO2O2S1[O2i202ivpB0120f4O3Q1Fg00@jS1\f7O1!s5%BCS1]!s5,C`S1^Q1?f7!tv1!tj>!s%/3Q!v=%_O1S1`!ti3a!s,%b!s,%c!sA/dg00DeS1eg00EES1fg00FIS1gg00GMS1hQ19!t`7M!tQ7!tl+TO!v=4iO1S1j!s<3kO2!|s$H3S1lQ1fO1O3S1mO4!yN$!v/'kQ1eQ1fQ1gQ!t_,M!v+7!tt/3Q1`O1S1n!t[3!s$+2O1Q!tE-o!tE2!{\8!ui5!y+0S1p!s/'q!s:,r!u7%g00HSS1s!u<$!|e%4!tU5t!tU;MQ!sz/u!sz+IW!v5%g00J[S1vO2S1w!sz1x!sz0g00K9S1y!vu2g00LKS1z!t_3{!t_2z!s^2f:!sX1!sU2O!sU39!sU5!{a@!~54|!x~73!s%48!s\1}!w1%S1~!t_38!s>$20!s>&20!tk-3O3O4!#4z$!s$,Q1>f;f:f9f7O4f4Q1\f9!~$$!u@&!#614!}'/21!u6F!{32!{H2!z;+!#6y'S22!ue/!s$5S23!xG224!wp/:Q23!tf'~!sL/5!sL1!tz9b!t;36!uZ@M!s+7!s%-!uC/S27O!uF6!uC%!t2A!}`2!s//U!sz8!t&c!sD+XO1S28!t2?S29!t5G!t+5!sA'!t,5S2:O1S2;!s:-!t0C!sp%:!sn0!sZE!t1/S2<!~-2!s$+S2=!yR;!vY/!s5'27O1S2>!tZ0!t1&?!t_'!#6:'v!{33@!#3N':!wr:!u1%!t-&S2A!t11B!uj-wO1S2C!t+/D!~c'!uE$]f;!~M/;Q1dQ!#:T0;Q1kQ!#9H0;Q1rQ!#8+0;Q1uQ!#7C0;Q1yQ!#6q0;!#6q5>!#6q<;Q1Kf>Q1NO2!s\3=!#6x9;Q!#6R+!#5t3!xM$S2E!#5t&E!#5tF?f>f=f;O4!#H-$f0!t8&<Q21Q!#4#0=Q23Q!#3l0=Q26Q!yS1=Q2?Q!xS-=Q2BQ!w]2!s?$>!su5>!su5>!su2>!su/!xR&?!xR/?!xR5?!xR5?!xR5?!xR5?!xR5?!xR6B!xR=?Q1KfB!xR8A!xR:?!xR?@!xR%F!xR'F!xRGCfBfAf?!xR4@!wH5A!wH5A!wH2A!wH4!s=$B!s`5B!s`2B!s`,!x$&C!x$/C!x$5C!x$5C!x$5C!x$5C!x$5C!x$6F!x$=CQ1KfF!x$8E!x$:C!x$?D!x$%G!x$'G!x$GGfFfEfC!x$4D!w35E!w32E!w32!s;$F!sK2F!sK'!wV&G!wV/G!wV5G!wV5G!wV5G!wV5G!wV5G!wV6J!wV=GQ1KfJ!wV8I!wV:G!wV?H!wV%H!wV'H!wVGKfJfIfG!wV4H!vv2I!vv2J!vv/J!vv5J!vv5J!vv5J!vv5J!vv5J!vv6M!#<s2I!sX2KfM!vy8L!vD%J!sb/K!u]+J!w#?K!sa%L!w#'L!w#E!vJ$K!vJ/K!vJ5K!vJ5K!vJ5K!vJ5K!vJ5K!vJ6N!zB=KQ1KfN!vG%!va%!s='!u}42JQ2K!u^7Q1>fOfNfMfKO4f0Q1]fM!uh/N!~95N!#D95!s/,a!#Bf6M!uL2!#N89!#U>1!y<3N!tT>!#C4-i!tO5O!tO=M!si4M!sA4!#Ub%S2P!t%3!s$+!#HbN!#FD,!sxC!zb,S2Q!uv129!vtI!s%>M!s%O4!tx<!s$$S2R!sGA!x?5S!uG2<!uG7M!s%~!u%F!s$@S2T!xi02CQ2D!ws%U!zk;!tM+3Q!#[;&!su,V!#3>%!|w:3Q!#KE2W!vQi2!#_a3!s$8!x-2X!#3T-!ud,O!#5|4O!#5|4O!#5|4O!#5|4O!#5|4O!#5|5R!#5|<OQ1KfR!#9E7Q!#=@9O!#9?>P!#9?$Y!xa'Y!#9?@Q1>fSfRfQfO!#=>3P!#6[4QQ2MQ!#5@0QQ2OQ!~[1QQ29Q!|M1QQ2<Q!z41QQ!yf1QQ2WQ!w{;R!tG5R!tG5R!tG5R!tG5R!tG2R!tG3!sQ,S!yB5S!yB5S!yB5S!yB5S!yB5S!yB6V!yB=SQ1KfV!yB8U!yB:S!yB?T!yB%Z!yB'Z!yBEWfVfUfS!yB4T!wf5U!wf5U!wf5U!wf5U!wf2U!wf=V!t25V!t25V!t25V!t22V!t21!sO,W!xp5W!xp5W!xp5W!xp5W!xp5W!xp6Z!xp=WQ1KfZ!xp8Y!xp:W!xp?X!xp%[!xp'[!xpE[fZfYfW!xp4X!wQ5Y!wQ5Y!wQ5Y!wQ2Y!wQ;Z!su5Z!su5Z!su2Z!su/!sM,[!xF5[!xF5[!xF5[!xF5[!xF5[!xF6^!xF=[Q1Kf^!xF8]!xF:[!xF?\!xF%\!xF'\!xFE_f^f]f[!xF4\!w<5]!w<5]!w<2]!w<9^!s`5^!s`2^!s`,!sK,_!wt5_!wt5_!wt5_!wt5_!wt5_!wt6b!wt=_Q1Kfb!wt8a!wt:_!wt?`!wt%]!wt']!wtEcfbfaf_!wt4`!w#5a!w#2a!w#7b!sK2b!sK'!sI,c!wJ5c!wJ5c!wJ5c!wJ5c!wJ5c!wJ6f!wJ=cQ1Kff!wJ8e!wJ:c!wJ?d!wJ%^!wJ'^!wJEgfffefc!wJ4d!vj2e!vj5f!vj5f!vj5f!vj5f!vj5f!vj5f!vj6i!v41S2_!sX2Kfi!vm8h!v8%`!sb/a!uS+f!vs?g!sa%b!vs'b!vsC!t]'g!v>5g!v>5g!v>5g!v>5g!v>5g!v>6j!z&=gQ1Kfj!#Wp%_!uq+g!#Wp6`Q2a!uR5Q1>fkfjfifg!#Wn$!sg$i!u\5j!u\5j!u\5j!u\5j!u\5j!u\6m!xt3c!sX2Kfm!xt8l!x9%d!sb/e!v%+j!xt?k!sa%f!vA'f!xt?!t[,k!v%5k!v%5k!v%5k!v%5k!v%6n!x_=kQ1Kfn!x_&c!u\+k!x_7dQ2e!u=3Q1>fofnfmfk!x]-m!uG5n!uG5n!uG5n!uG5n!uG6q!xJ3g!sX2Kfq!xJ8p!wg%h!sb/i!ul+n!xJ?o!sa%j!v+'j!xJ=!tY,o!ul5o!ul5o!ul5o!ul6r!x5=oQ1Kfr!x5&g!uG+o!x57hQ2i!u$1Q1>fsfrfqfo!x3-q!u25r!u25r!u25r!u26u!wx3k!sX2Kfu!wx8t!w=%l!sb/m!uW+r!wx?s!sa%n!uo'n!wx;!tW,s!uW5s!uW5s!uW6v!wc=sQ1Kfv!wc&k!u2+s!wc7lQ2m!tk/Q1>fwfvfufs!wa-u!tu5v!tu5v!tu6y!wN3o!sX2Kfy!wN8x!vk%p!sb/q!uB+v!wN?w!sa%!$;K%Q2r!wN9!tU,w!uB5w!uB6z!w9=wQ1Kfz!w9&o!tu+w!w97pQ2q!tV,Q1>f{fzfyfw!w7-y!t`5z!t`6}!v|3s!sX2Kf}!v|8|!vA%t!sb/u!u,+z!v|?{!sa%v!uE'v!v|7!tS,{!u,6~!vg={Q1Kf~!vg&s!t`+{!vg7tQ2u!tA'Q1>p+01@f~f}f{!vh-}!tN5p+01A!u<%w!uw/!{F0~Q1Kp+01!$%k%!sC%!s@'!v<<!tR$!t%%!$@|&2y!v?5!t5+!sV$!t8&C!wp7!tQ$O!#HD7!sb&!v65wQ2x!t8%!v4&D!t,$!sq$!to%!v=+!uX&!tN$E!tN;!#~q%z!vJ/{!tT/!$#W62zQ2{!tT'!$Sg$@Q1vf0O2S2|Q1E!uz$!$Nh4}!#hD+S2}f!yb$@Q1Kf2f1O2S2~Q1W!yx%!sh+Z!sL'2~!#opN!#qO13Q1_O1S30!tM+3!#j+:!sG+!#3N&g00M\S33Q10f2!vm&!#~b$O3Q!s=%1!ti$6O1S34O3!#40$S35g00N6Q1=Q1<Q1=O1Q1BQ1D!s%$!uV%!$Sa%Q2}!uZ%3!$RJ&S36!sD,!tA%!#|&$!vP'!s8&!$R|0[O2!$P7%0O3g00NXS37f1f5f4O3i212HWpB1121i221W!sQ$2!tb3!tG5L!tG4L!tG<!y\$=O1!tM$OcS38Q37!s;'!$Wz$e!sP$1!v5$!$Wc%!v>;!tZ5O!tZ4O!u{@Q!uv$7f6O3!up%!t1EP!t14P!ue>eQ1=!z|$3!t;$!s7&3f2O3f8f7!tE'!#RI$i231l!s7$3f0!uqSR!tf4R!uqF:f9!uqMS!t14S!uqBg00P?S39!$[}%3f2O4!v'&!t<DT!t<4T!t<=33!vH$DO1S3:f!#w@$=Q!tG+6f5O4f4O3S3;O3!|j-Kf>f=O2f7!t6$f6f>!t$$37f5!s@$3O2S3<!#W0'33Q3:!zn$!t8$=!t634f3O4f2O3S3>!~\%3:Q!sM55f4O!{S$S3?!{q$P_!sO&3:!u>%p-0f0g00Q;g00QWS3@n1011230002!s%$!s#$i241!|?%4Q38Q3;f0O6Q3@g00R4Q3<f0O2i252H0pB2125i261H!sV$6f0O1!s0%Q1D!tF$!#3z-!$aA&1O3S3A!#4//I!sA/BO2O2S3C!s^&3A!wq&Y!x'4Y!x'%!sX%O2!#7f&W!s8$!sb'!$]n$3DO!#3~E[!t14[!{W=1!wT+1eQ1D!}8%!w]3<f;O4f:!}b%!sS-!wq$!sS3=f<O4f;O!$e]$RSS3E!x2$:!x2+Q3:f0f5f0i271p!x-2127123!x%&!t5%5!$`N$!t51>f=O4f<O3!xH%3Q3:f!s6$Q!t>%!x&&!t>$1Df0f7f1!t9E6f5!t95?f>O4S3Ff=O3f1!t<%1Df6Q3F!#:h%Df7!sU,@f?O4O3!{|%1Df8!sA,Af@O4!v6$S0S3G!ts$!sB'BfAO4!s8$!uB$9fAO3S3H!xU'!y`4c!xU$S3I!xX/c!xX$S3J!yf,!yKIe!yK4e!yK<S3Kf!#342MfLO2fF!#34$EfM!zn%LQ37fD!sC$3S3MO2S3NpB1125!s+$6!#3F$!s|$7!un&8f@!vZ%HQ3GQ3:fB!}:;!vY,EfDO4S3OO3S3P!}J7Q!sB%Q!u?%!vf%P!u^&d!up4d!}H&Q!}H4Q!t$&P!}H&!vxGf!t-4f!}EA!vu/NfMO2fG!vu%Ff!so%37fE!s@$3O2!vl10123!vJBDfCO4S3RO3S3S!vJ9!sB$T!vJ/SQ!y}'3JQ!sA%!v60T!sC&S!v633KfC!{V%NS3UQ3LQ3M!t5&!s%,eg00SiS3Vg00TUS3Wg00UAS3X!$t,$UjS3Y!s1%VSS3ZQ!s%1g00W2S3[!#ES$\O1S3]O1S3^O1S3_O1S3`O2S3aQ!sv$Q!sq$Q3^O2S3b!s4'[O2S3cO3S3d!t|$WQS3eO2S3fQ1eQ3VQ3W!se'!sn&g00X=!s-&f!s-%YG!$gp%Q3bO3S3g!t@1\O2S3hQ3cO3O3S3iO3Q!t2%j!t24!sW%_O2S3k!s:1]O2S3l!s:'h!s='ZQ!uv$2S3!#W^$!t%'n!u5;Q3lQ3mO3S3o!sS+p!sS4!tK+g!u,&!sP$!sM'p!s/4!s_/i!sT2!sB/d!sB2n!tH=bQ3o!tH=!we+j!s8-lQ3V!#Pf'!s$:Q1<!sL$g00YeS3q!t:$q!x6%ZCS3rQ10f4O2f2g00ZaS3sQ10O1O4f1!sN%Q!sI%5O2f3Q!sD+O4g00[?S3t!s7$g00[]S3ug00\AS3v!s;'\lS3wg00]KS3xQ3xg00]kS3yg00^KS3zQ!sQ&Q3wQ!sG$Q!sB%oS3{!sB7Q!sY<_SS3|!sB:`7S3}!ui%`bS3~Q10Q15O2S40g00aES41g00alS42Q10Q2}O2S43!uY$bOS44O7Q!t&9Q!s}$Q!s]%32O2S45Q41Q!t1&!$A3%2S46O4Q44O7O7!u8:!t/B0Q!tq$boS47!t:$!t/%PO2S48!tN&1NO2S49O3S4:!t=&!s|B!sq$!sf,QO2O3Q41Q!t}-O7Q!wP;!v0E1WO2S4;!sy0!u_F!sd'ZO2S4<!tY-g00cRS4=Q3xO1Q3u!y8N!u<Y3!x;-4O2S4>!vwO>!sa'3!xv+?O3S4@!uZ$;!y%E!u%W<!t'$!tvJ!tX%5!tX-!tAW>g00d4S4AQ!z7K?Q4A!|D'!vv$B!xT-O7Q!xQC!t'@!}8$48!tX'!sr+!}-W@!zzU>!uA,8O8O8g00d[!s],yO2S4Cg00e=f0f2g00eoS4Dg00fIS4Eg00fiS4FO2Q33Q!s6$gIf0f2O2Q4FO3dg00h5!yl$vf1O3O4S4Gi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Ob$;i2<4__x!#Bv$<i2=4__x!#JJ$=i2>4__x4!s4$>i2?4__x5!s4$?Q!#@k2!#Bk+f3!#BM,f2!#B>+f3Q1Kf4!#DV/f4Q1QO!sM&!#BJ,!#`d%f3!#BH,!#a&&2}f1!sf+1f2O2S4H!#aP6!sL&4HQ!#`;'!#_w+Kf5!#`302Q!#`'+!u3&6!u1'Q1Kf3f4O2f5!tf%6f!sP$!#IO&!s+012;!s+$<!s+$=!s+$>!s+$?f0p+01ffFfGfMfNf2fKp+01]O8i2@7__arith!wn$@fCf0O1O4Q3Nei2A2H!wj%Ai2B2H!x+%Bf:f0O6!sV$A!s8$5f9!s8+!wp%!#U>%2!s00!sd&0!#]0$!s4%!sf%!sZ%!#H0$i2C1x!s1$Cf3f2f1f0O4n2012!#Pk$0002014112C!s7+Q3:!#LO%0Q3?!#I\1=f<O!vs&@f5f=O!#I\%4!s@$3!vm,0123Q3>O1f0Q4D!sz$?O2!u4'Q37Q3>f;f:!#ad'i2D2I!#X#$D!s+$2i2E2hi!s2$Ei2F2lo!s2$F!u<$2i2G1zn200112701012112G12Gi2H1a!sP$Hp+01Fp+01AO6i2I2H!w%%Ii2J2Hk!s2$Ji2K1!s1%Ki2L1!sH%L!{z&2|Q35Q37!so$!#Vp$!y@4K!s+$LQ3U!vH$!#js&D!$th&S4I!s?3!$oU$S4J!s?3!$O|$S4K!s?3!$fU$S4L!s<0!$f[$S4MO2S4NO2S4OO2S4P!}<&FQ!so5!$Jj$S4Q!s?3!$E9$S4R!s?3!$@2$S4S!s?3!$;U$S4T!s?3!$7J$S4U!s<0!$7P$S4VO2S4WO2S4XO2S4YO2S4ZO2S4[O2S4\!ss2!$1~%S4]!s?3!$+`$S4^!s?3!$#l$S4_!s?3!#{J$S4`!s?3!#wR$S4a!s?3!#t%6H!#w[14bO4S4c!sa3!~t$H!#C[%d!sn6G!sn3eO4S4f!sk0!#tW?FO2O1S4g!sA&4g!#tW0S4hO4S4iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pO2Q3UQ4IQ4Pg00hTS4q!tR&Cp+01E!x0&1Q24fwp+01Ap+01@f0Q21g00idS4r!#RD&`O1O1S4sO1S4t!#LQ&!#L3&!#KF&Q!#K=%!#E[GvO2S4uQ41Q!#?M'Q4CQ4G!#;u$!#;i$!#;`$Q1@Q1vQ34O2f!#d^$@S4vp-0!tWE!#ELr!#KQ%1O2S4w!#ELNwQ4BO3S4x!#E<~!#E<$!tfJx!#E<1g00jDS4y!sZ7f2O6S4z!#D4$!wk9i2M4__p!#;G$M!wc$!#>V+!vP$!#9c$Q21!#E4%{!#>Y5!sO+4{!#>Z%f0!#=f%12Mf0Q!#>h&Q21!}D&I!}D&|!#>o&Q34Q34O3S4}!#::'@O4!#8?%CQ21Q4rg00jhS4~Q2!$j#$3S50eQ50eO:!|D$JQ4OQ!|?93Q25fs!|?13Q4tQ!zR~!zRF3O2S51!zRN5!}1$3S52!zR~!zR%!tfJ!tX&!#Lh,!z2A!z&:3!z&,3!z&%53!z&8!sO&53!z&C3Q!yu$!yg;3Q4rQ4~Q25!yb'4eQ54!yb'KQ4N!yb:6Q2=fc!yb16Q!#6v+!s%~!s%94s!$&/355!s956!s93!s$E!#9+au!{Q,!$+}$30O1S57O1S58O2S59!#9<H58!#9<+!}e~!}eD6O2S5!#[XN5:Q59O3S5;!}e~!}e&!tfI!tX&!}ec6!}e,6!we$S5<!}e8!sO&5<!}eC6Q!#8\,58!#PN&!}p66!}p'=!zc$3S5=eQ5=eO:S5>!}s$LQ4M!}s:?Q2@fk!}s1?!}s'!#l~$5?!{]q!#]G$5@!{RI!sX+!#Am'5A!{Z~!{ZD?O2S5B!{ZOBQ5@O3S5C!{Z~!{Z&!tfI!tX&!{Zc?!{Z,?!xG/D!{_8!sT&5D!{_C?!{_/!s}&!#AB$5E!{g9?!{g'@!{g'FeQ5FeO:!{[:BQ2Dfj!{[1B!#A4~!#A4HBO2S5G!yqOG!#A4%H!yq~!yq&!tfI!tX&!yqcB!yq,B!#A4%I!yl8!sO&5I!ylCB!#A4@B!yY'D!yY'JeQ5JeO:O4!s$%Q3UQ4\Q4p!#AE&[Q!#6\%QQ4Z!z#:MQ2Nf_!z#1M!z#~!z#JMO2S5K!z#OK!z#&L!z#~!z#&!tfI!tX&!z#cM!z#,M!z#&M!z#8!sO&5M!z#CM!z#AM!z#'N!z#'NeQ5N!#H5&RQ4Y!yb:OQ2Qf[!yb1OQ4rQ55!#Eor7O1S5OO2S5P!#=;H5O!#Eg~!#EgL!u&$Q!{?OQQ5PO3S5R!{?~!{?&!tfI!tX&!{?c!%zT'Q2O!we$S5S!{?8!sO&5S!{?CO!#Eg/O!#Eg=O!{J'Q!{J'TeQ5T!{J'SQ4X!{J:9Q2SfW!{J19!#6-~!#6-H9O2S5U!ymOU!#6-%V!ym~!ym&!tfI!tX&!ymc9!ym,9!#6-%W!ym8!sO&5W!ymC9!#6-@9!yb'S!yb'XeQ5X!yb'TQ4W!yb:<Q2UfS!yb1<Q4rQ56O1S5Y!#61o!#Tw$ZO2S5[!#61IZ!#LA-\!{E~!{ED<O2S5]!{EO]Q5[O3S5^!{E~!{E&!tfI!tX&!{Ec<!{E,<!wh$S5_!{E8!sO&5_!{EC<!#64/Z!#L7%`!{S9<!{S'U!{S'aeQ5a!{S'UQ4V!{S:VQ1tfO!{S1VQ5?Q!#S3~!#S3DVO2S5b!ypOb!#S3%c!yp~!yp&!tfI!tX&!ypcV!yp,V!#S3-d!yu8!sT&5d!yuCV!yu%!#Rx:V!yg&1t!#Zh$eO3S5feQ5f!#R{<WQ2XfN!ya1W!#<r~!#<rHWO2S5g!yaOg!#<r%h!ya~!ya&!tfI!tX&!yacW!ya,W!#<r%i!y\8!sO&5i!y\CW!#<r@W!#4E&X!#4E&jeQ5j!#R{,!#S#']Q4o!yn91dQ1mfJ!yn01d!yn~!ynI1dO2S5k!ynOk!yn&l!yn~!yn&!tfI!tX&!ynb1d!yn+1d!yn&m!yn7!sO'5m!ynB1d!yn@1d!#4L&m!yn'neQ5n!#;5&^Q4n!yb:kQ1ofF!yb1k!yb~!ybJkO2S5o!ybOo!yb&p!yb~!yb&!tfI!tX&!ybck!yb,k!yb&q!yb8!sO&5q!ybCk!ybAk!yb'o!yb'reQ5r!yb'_Q4m!yb:rQ1tfB!yb1r!#Aq~!#AqG1rO2S5s!ybOs!#Aq%t!yb~!yb&!tfI!tX&!ybcr!yb,r!#Aq-u!yg8!sT&5u!ygCr!#Aq?1rQ!#Ad$veQ5v!y]'`Q4l!y]:uQ1xf>!y]1uQ4rQ3^!#`,r5O1S5wO2S5x!wN'!#PzAw!#`,~!#`,K1uO2S5y!{:OyQ5xO3S5z!{:~!{:&!tfI!tX&!{:cu!{:,u!we$S5!$8Y7!sO'5!$8YB1u!#Pw/w!#`,<!zT%4~Q1x!#6%&|eQ5|!{J'aQ4k!{J:yQ1{f:!{J1!&$A7M!%4,0!%4K1MQ5!&KO8!s$2S5}!#=j~!#=jG5}O2S5~!zrO~!#=j$60!zr~!zr&!tfI!tX&!zrb5}!zr+5}!#=j$61!zr7!sO'61!zrB5}!#=j?5}!zg'!$J?/!z1F!&M#,!%;1C62O!%?k01O1O3e!|=,y!tT'{!sA&!|6&cQ4j!|6:zQ4bf6!|6062!{1~!{1I62O2S63!{1N63!{1&4!{1~!{1%!tfJ!tX&!{1b62!{1+62!{1&5!{17!sO'65!{1B62!{1@62!y[&4!&ga$66!yy0zQ!s7$!yo&fQ4i!yo94dQ4ef2!yo04!#SJ+!u]$!yu6r!%5$$2!ywC!$Lf93O6!sXR4O6!xyY!z4$4>Q49O3S67Q4AQ67!zoIBQ4AQ!$kt3!y+>;!y2%i2N4__p!$cG$N!vd-Ef1Q1Ef!$eo+Q1Kf!$tz%68Q68!x]'!y#'!$e/$M!s+$N!y3%!y\%4|!z,+4|!z,&9!yg&!zS,!sL'69!zH&p+01IO3!yc44!#S>&4e!#4@$S6:eQ6:!#`a;1|Q4hf1!yM01|Q5YQ!#n6~!#n6C1|O2S6;!#4>N;!#n6$6<!#4>~!#4>$!tfI!tX&!#D=b!y7,1|!#n6$6=!#D=7!y:'=!#D=B|!#LL%!#n$81|!yY'h!yY'>eQ6>!#`a1!#`g%!%Sr$Hp+01Gp!$hG&DO4ei2O1D!t'$O!sK&!sF,!z:$C!sK$P3R1!$jW$Pi2Q2R9!s2$Q!$id$n2011!$kf$12!s/&!sF$6i2R2R8!s2$R!sRES2R7!s2$S!sRET2R!$m]$T!sR'1!sR<U2R!$n7$U!sREV2R!$t?$V!sREW2R!$oC$W!sREX2P!uR%Xi2Y2P!u2%Y!s^21!s^5Z2P!u2%Z!sRE[2P!u2%[!sRE\2P!u2%\!sRE]2P!#6Z$]!sRE^2P!$^z$^!sRC!xRE_2Q!ur%_i2`2Q!uR%`!tREa2Q!uR%a!sREb2Q!uR%b!sREc2Q!uR%c!uRb1i2d2CX!s2$di2e2WM!s2$ei2f2MU!s2$fi2g2LC!s2$g!s+$2i2h2m'!s2$hi2i1m!s1$ii2j2P!$ry$ji2k1t!s1$ki2l3ct!$v_$lo").
Qed.

(* [comment removed for export] *)
Lemma zeros32_hdr : forall m A, fill_at m A 32 0 ->
  rw_cells asegs m A [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].
Proof. intros m A H. eapply rw_cells_recast; [exact H | cbn; tauto | vm_compute; reflexivity | reflexivity]. Qed.

(* [comment removed for export] *)
Lemma mtx_to_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 b)].
Proof.
  intros m b Hb H. eapply rw_cells_recast; [exact H | cbn; tauto | | reflexivity].
  cbn [cells_bytes cbytes app]. replace b with (b + 256 * 0) at 1 by lia. rewrite (le4_two_bytes b 0) by lia. reflexivity.
Qed.
Lemma mtx_of_C4 : forall m (b : Z), 0 <= b < 256 ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 b)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 b); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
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
  /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
  /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]
  /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) 32 /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) 512
  /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) 16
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
    /\ munch [(sp0 - 96, sp0); (a + 24, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp0
    /\ rw_cells asegs m' a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 nsec)]
    /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 (nsec + 1))]
    /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 0)]
    /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) 32 /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) 512
    /\ rw_cells asegs m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ junk_at m' (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) 16
    /\ rw_cells asegs m' (PA + 8 * nsec) [C8 (Z_to_bv 64 a)].

Lemma large_tail_spec : forall RNG (sp0 : Z) (vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v : word)
    ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s4 s6 s7 s8 s9 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (a ms size PA nres' nsec k lo : Z) (srt : byte) (fj jstats jbsl jglob jslot : list byte),
  stk asegs m lo (sp0 - 96) -> ATOP <= lo -> lo <= sp0 - 96 -> sp0 < 2^64 ->
  mem_inv asegs m ->
  rw_cells asegs m (sp0 + -96) [CB 8 fj; C8 v9; C8 v8; C8 v7; C8 v6; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)] ->
  rw_cells asegs m a [C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 size); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres'); C8 (Z_to_bv 64 nsec)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x80)) [C1 srt] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats] -> rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C4 (Z_to_bv 64 1)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob] ->
  rw_cells asegs m (PA + 8 * nsec) [CB 8 jslot] ->
  ablk a (a + ms) -> a + ms <= ATOP -> (a + ms <= PA \/ PA + 8388608 <= a) ->
  ablk PA (PA + 8388608) -> PA + 8388608 <= ATOP -> 0 <= nsec -> 8 * nsec + 8 <= 8388608 -> 0 <= nres' < 2^64 ->
  73728 <= ms <= 536821760 -> 34 <= k <= 47 ->
  rng_aimg RNG -> rng RNG lo (sp0 - lo) -> rng RNG a ms -> rng RNG (PA + 8 * nsec) 8 ->
  evtF asegs RNG (large_tail_post sp0 vra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 s10v s11v gp tp a0 F fc a ms size PA nres' nsec lo fj m)
    (MS (mkR ra (Z_to_bv 64 (sp0 + -96)) gp tp t0 t1 t2 (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2b0))) (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40))) a0 a1 a2 (Z_to_bv 64 nsec) a4 a5 a6 a7
             (Z_to_bv 64 ms) (Z_to_bv 64 k) s4 (Z_to_bv 64 a) s6 s7 s8 s9 s10v s11v t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x264)) fc None m (seg_rom asegs)).
Proof.
  intros until jslot. intros ST CEIL LO SP64 MI FR I64 ZH INS SRT JST JBS MTX JGL JSL AHI ACE DAP PA0 PA1 NS0 NS1 NR MSB KB RIMG RSTK RCH RPS.
  pose proof AHI as AHI0. pose proof PA0 as PA00. clear AHI PA0. destruct (ablk_int _ _ AHI0) as (kA & AHI & AHIa & AHIb & AHIc & AHId). destruct (ablk_int _ _ PA00) as (kP & PA0 & PA0a & PA0b & PA0c & PA0d).   (* [comment removed for export] *)
  atop_facts.
  pose proof (munch_refl [(sp0 - 96, sp0); (a + 24, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (PA + 8 * nsec, PA + 8 * nsec + 8)]%Z m) as MU.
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
  destruct (c8x4_of_junk _ (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) (ex_intro _ jstats JST)) as (w1 & w2 & w3 & w4 & AST). clear JST.
  step. step.                                                  (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  zstep. zstep.                                                (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  (* [comment removed for export] *)
  destruct (junk_split _ (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) (8 * (63 - k)) (512 - 8 * (63 - k)) ltac:(replace (8 * (63 - k) + (512 - 8 * (63 - k))) with 512 by (clear; lia); exists jbsl; exact JBS)
              ltac:(clear -KB; lia) ltac:(clear -KB; lia)) as [JB1 JB2].
  destruct (junk_split _ ((addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) 8 (512 - 8 * (63 - k) - 8) ltac:(replace (8 + (512 - 8 * (63 - k) - 8)) with (512 - 8 * (63 - k)) by (clear; lia); exact JB2)
              ltac:(clear; lia) ltac:(clear -KB; lia)) as [JBW JB3]. clear JB2 JBS.
  destruct (c8_of_junk _ _ JBW) as [wb BSL]. clear JBW. destruct JB1 as [bs1 JB1]. destruct JB3 as [bs3 JB3].
  remember ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k)) as BSB eqn:HBSB.
  replace ((addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) with (BSB + 104) in BSL by (subst BSB; clear; lia).
  replace ((addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k) + 8) with (BSB + 112) in JB3 by (subst BSB; clear; lia).
  step. if_cases KM; zify_cond KM.
  all: try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => let pcv := eval vm_compute in (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x2a8) in constr_eq pcq pcv; step end.   (* [comment removed for export] *)
  all: zstep; zstep.                                           (* [comment removed for export] *)
  all: setreg 11 (Z_to_bv 64 BSB) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by (clear; lia); subst BSB; clear -KB; lia).
  all: step.                                                   (* [comment removed for export] *)
  all: zstep.                                                  (* [comment removed for export] *)
  2: step; step. 1: step; step.                                (* [comment removed for export] *)
  (* [comment removed for export] *)
  all: destruct (c8c8_of_junk _ (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) (ex_intro _ jglob JGL)) as (g0 & g1 & GL); clear JGL.
  all: zstep.                                                  (* [comment removed for export] *)
  all: assert (AMO1 : amo_aligned AD (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0))) = true) by (apply amo_alignedD_intro; [clear; lia| reflexivity]).
  2: amo_stepA AMO1. 1: amo_stepA AMO1.                                       (* [comment removed for export] *)
  all: zstep.                                                  (* [comment removed for export] *)
  all: assert (AMO2 : amo_aligned AD (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c8))) = true) by (apply amo_alignedD_intro; [clear; lia| reflexivity]).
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
       [ replace ((addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k)) with ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k) + 104) by (clear; lia); exact (junk_of_cells _ _ _ BSL)
       | replace ((addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) + 8 * (63 - k) + 8) with ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) + 8 * (63 - k) + 112) by (clear; lia); exists bs3; exact JB3 ].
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
               F (Z_to_bv 64 (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x21c)) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 ms) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x1b8)) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_alarge ()) [] "#+k:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g00l0g000NS10g0011S11g001OS12Q!s%1g0024S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%yg00m8Q!tq$@ES1;!th$!t`&<O1S1=Q1:O2Q10Q11Q!td%>O1S1?!sc%2YS1@!sD'5O1O1O1pB100!u{$0S1Ag00<aS1Bg009VS1Cg00?gS1DQ!v-4!s%:;Q14!t_%E!t-%!s$7S1Ff0O2Q1Cf0Q!t'N!t-%!s+%!s%D!v6&GO1S1H!tP5IO1S1JO1!s$CS1KO2O2S1Lg00M\S1MQ!vE$mdf1!u2:8!sf1NO1O2g00J[S1OO3g00nDfT!sb4N!sZ,Q!w7Q!s+2!s>+!ux&PO1S1QO1!s$J3g00oFf3f2f1O3Q1B!s%$CQ1Og010`S1Rf3!uH%126S1SQ!s7%g012R!u/'!tH&!u[%8O1O2S1UO2O2!sr'D!tr'!zD$S1VO1S1Wg012oS1X!sy&O1S1Y!y=$Q1Y!sZ$!xK+!{T$ZO1S1[!sN%\O2!t-+!t}&Q1Rf4O1O2Q!ts%4O1Q!tT1WQ!t:%!zp&]!t:&]Q!su%g014FS1^g008ES1_fWg015IS1`g016PS1a!}P'MQ1`f1g016jS1bg017kS1cfXfWfVfUfTfSfRfQfPfOg00GMS1dQ19Q1Rf7!tn%!s5%D!x<7!s+~!s+j!wR$e!y\1S1f!s,%g!s<1hO1S1iO1S1jO1!s$5S1kO1S1l!sB7!s$P2S1mfL!vw1!t|%2!s2~!s2lQO1S1n!uF,S1oO1S1p!u\1S1qO1S1rO1S1sO!u{51S1t!s,%u!sD7!s$N2S1v!vk4!u,/!u3/!s>~!s>RHO1S1w!uB1S1xO1S1y!s2%zO!ui;1S1{!s1,|!sN=!s$D2S1}f0fH!v_%f7O2fGfFfEfDfCfBfAf@f?f>f=f<f;OOf:!sN%g00?JS1~!#8Z3;!s+4!s>+!ua&S20!tY9S2!#9Q-!vQ+6O1S22!u$/O2S23f9g00cRS24Q1:O1S25f8g018lS26Q1_O1O7O3i203a6'pB0120O2i213ms!s5%1Q1bQ1c!#5X2fNfMfLfKfJfIfHfGfF!v7&5O2!v39f:f9OOf8!z@'~Q2!#;i1!uA+P!ui22S27O2S28f7Q25f6Q!u1,4f0!#8y/6!#8y,6!#8y;7!vf%9!#8y$29!#8y+:4Q1_fZQ1`Q!#8g2!v#&[fZfY!#8c0!uI'Rf:!tM%mfOQ1vQ!yH$K!v7&:O2S2:!vN,!vD3OOS2;f=Q23f<Q25f;!u\-3!w`'!wY0Y!#:96!w_/!tH&8O2S2<!tD9f=f<OOS2=f;Q28f:Q25f9!tH,S2>Q1bg01;@S2?Q1:Q!s+@g01;m!y~&@g01<ZS2AQ1:f<O2Q2@O4Q!s5%KO2S2B!s8/SO2S2C!sr'@!s<&D!s]&S2D!sP+WO2S2E!tJ1!sV'H!sV+F!s8%!}<'1=<S2Gg01=\S2HQ19Q2<O2S2I!z@$3!|<%O2!sv3@!sv+JO4!tP+YO2S2K!uz7!s^'I!s^+L!s8&QO2S2M!sN3B!sN+N!t++UO2S2O!s~9F!sV+P!s8&MO2S2Q!sN3>!sN+RO4S2S!u3%5!x'=!s_'J!s_+T!s8&RO2S2U!sN3C!sN+V!u/+VO2S2W!s~9G!sV+X!s8&NO2S2Y!sN3?!sN+ZO4S2[O4S2\!sB&XO2S2]!u4>!xB$!yk/PO2S2^!t23A!t2+_!sP+TO2S2`!u29E!sV+a!s8&LO2S2b!sN3=!sN+cO4!s$%f;!#<^,!#5;-!#;>3!#8;&S2dO1S2eO1S2f!#5[2g!}V6hg00H3S2ig01>FS2jO1g00eoS2kQ1@!}B$Q25O2g00S0S2lg01?Kg01@SS2mQ1`!tC%ng01AZ!s~'g01BeQ1_g01D0!u8-4O1S2oO2S2pg01DWS2qg01ECS2rg01EoS2sQ1=!sQ$ZO1S2tg01FRS2u!s<';!#;?6!s+%nO1S2v!#8G11S2w!}R$3Q!t%,EO1S2xQ!s|+!s\$!sI'1Q1PO1S2y!~7'Q2uQ!s4,O2O3S2zO4S2{g01GEQ!#5P-O5O3f9O3O2S2|Q2nQ1MQ2nf0g01GnS2}Q!vP&g01I6S2~Q1`Q1b!|d=!s+%cQ2b!zT&`Q2aO4S30Q!{/,!#3$%!w,&2GQ!#4N$!#7a$9O2S31O2!#4U2_!#4=,ZO2S32Q2\!~BE!#6q$S33Q2CQ2DO4S34Q!#6K+!#63%fOO2S35Q!#5K$S36Q!#5D?Q!to$!uW%MQ!#4x$OQ2SO4S37O4S38O4f<Q2gf;Q25f:!z|,Q2iQ2jO1!w8$39O3i221mpB0122Q2l!#9G$J=S3:Q2<Q2HQ2yQ2zO2S3;O2!vR$MQ2nQ!w_,Q!wZ>!w;7f0O2S3<!vn$S3=O4Q!vg-!u-%g01KD!w`$8Q2pO3S3>!u>@Q!u>%31b!u>$3!u>%!#A',7Q2o!#?z$!u6eQ3:Q31Q3;!y+/!u94f0!u$E!t{'k!t_82h!wq1?O2Q3>g01Ki!uG+6g01M3S3@Q2rQ2<g01M[S3A!}3$9Q2zO3O3g01NFS3B!x=$zO2O6!uy'|Q3?O3eg01OOQ1_Q2>O2g01PT!s3$!#@+7!~N$>!#O~6!s/$2w!#3S33CQ2uQ1>Q3C!~g$3DQ2{Q2oQ!#6&%?O1S3E!vy$?Q3DO2S3FO2Q1MQ3Eg01Q\S3G!t^$8O2Q3FO3dQ2kg00fIS3Hg01R^S3IO2S3J!sZ$Hg01S>S3KQ3DO1Q3I!sW%Q1@g00;gg01T>S3LQ1AO2S3MO1S3NQ2AQ3Mg00P?S3OQ!sD$!ts%O4O2S3P!t^&Ng01TjS3Q!t&&PO3dO>!wK$U[Q2jg01V<fZO!}Q$lQ1Af8Q1AQ1^Q1_f[!#F]=\!#F_4!#F]+;!#F]&P!#F]'!#TM%f;O2S3R!#J/-!#EA0OOf>!#;S<!#;J$dO1S3S!wq%TO1S3U!x'+2S3Vf=Q25f<!#G><S3W!|JN!#6o&!#cD%!#6\3!|V4!#4q6O4i241z!tN$4!#4b'WAS3Xg01XGS3Yg01XgS3ZQ11!ub$e!uW%[Q2sQ3[!tJ$hO1S3\Q2uQ3[Q3\!z[%]!#8E%QO1S3^O2S3_O1S3`!wz':f0!vo4!s%>i!{u3!vz/a!~`/1:Q3a!y~%!vE+3_O2Q3aO3e!s=&3`!s5%g01YOS3b!}A$9g01Z:S3c!|s$[!uh$!u5$dQ3]Q1dQ3dQ1OO2S3eO5O3S3fg01ZbS3gQ3]O1!~m%1:Q3fQ3aQ1:eO3g01[hS3h!zv%3W!xLT9!xL@S3i!xO?!#3j3;!zv1!{,+!#^G%S3!#^P3S3k!#3|&k!xG%lg01]3S3m!#@c%3^!#@[+!sf$2O3Q3]O2S3nQ2o!{9,!tz%!uq0!#=U5!x'$S3o!#=V%Q2KQ37O4!uW$!yF9;Q2fO1S3pO1S3q!y-/r!#905kQ!#5z+lO2S3s!#5z&Q!#5u%gO2Q3sO3dQ!#5`&Q3KQ3l!#5[-!#5A&Q!#5<'!uc$!#5<$t!#5<&Q3Q!s^&tO3dg01]_S3u!xN$:Q2}!#B_HRQ2Q!#@-%OQ2P!v1%!sB&T!yE3:!yE3N!#BI,[O2S3vQ36O4S3w!#BLB!#C|$S3x!#D#+yQ2]Q!#?O'!s\8!t]$2:!#B1'UQ2VO4S3zQ2WQ2[O4S3{!x<$=Q3r!#V%42i251t!~'$5!|V%f0O5g00OcS3|!#?t%3XQ3YQ3ZQ!#44/qO1S3}!#44&}!zk%~O2Q3^O2S40O1S41Q!#4+U!#c]7!yw$42!#4#142!#4#140O2Q42!#4#+41!s5&!#3z&Q!#3u'3dQ3~Q!#3b%43Q3gQ3~!#3],43Q42!#3]$Q!#3X$\!#;P=]!#;R4!#;P+<!#;P&Q!#;P'M!#;P%<O2S44!#^[0!#;R-OOf?Q3Vf>Q25f=!#[+=!~A&!y~4!y\%!s8&LQ3o!#5&%S45Q32Q!y5=!#4|E!s>+r!#4n'46!x#3S47!#5%%47!y<$48Q!#4|'!x}&G!sO%9!#51+!sn$2O3Q3~O2S4:!#510!u\-!u=%!s>&!{]%!ub%!#V:%!y;$S4;Q2Z!#So'=!#?B5!#4y/4<!|:4!#4y/48O2S4=!#4y13rO2Q4=!#4y248!#4y@!uS$O4O2S4>!#4y-!s^$4>!su$!#4tRZQ2Y!~q&WQ2X!#3I-33!#4t2;!#4t+S4?O2S4@O2!#3O$4A!#4}'\O2S4B!yl92^!yl+CO4S4D!#5DB!#6a$S4E!#6d&S4F!#6g/3o!#6K%S4GQ3v!sm:!#:`$R!#5U'!#Q^%4H!#;//3<!#:|%!xk$>Q4<!#DK4!|U%5!~T%f0O5Q!#5VA;Q1zO1S4IO1S4J!#5^%4J!{H%K!#5^'LO1S4!#4P$!#BdT2Q!t,%N!|b3!zi/O!#5k2O!#5k2LO2Q4O!#5k,M!s5&!#5k74K!#5k'PQ3gQ4K!#5k-PQ4O!#5k/]!#5k=^!#5m4!#5k+=!#5k&R!#5k'N!#5k%=O2S4Q!#mJ2!#5m+OOf@Q3Vf?Q25f>!#5kC!zM/!yd/!y=24;!y=+S4R!y@9!#5kB!s;+;Q!w|,S4S!x#3S4T!#5k&T!yI%U!#5k0HO1S4V!#5f,S!#5f%4KO2S4W!#5f/!s+<Z!#5Z&OO2S4X!~p4!~=$4BQ4C!#L%$!um&!za6;Q3pO1S4Y!z9/Z!|V4!#5|0UO2S4[!#5|14<O2Q4[!#5|3U!#5|AW!#5|'\!#5|/UO1Q4\!#5|WJ!~y$!v2$EQ2FO4!y2,3x!#5|2<!#5|-]O2S4^O2!#3v%!#gB+!s?$!#gB&!#5&1!#^/%O4S4aO!#_eC!#7f$S4b!ww'S4c!#7l/3oQ2VO4!x0%!sj9!xk%4!#5v'!#E0$!#7a/4;!#7a%O4S4dO4f?Q4Z!#?U4!#5v'PQ4O!#5v/g01^hS4eQ3RQ4@O2S4fQ!#5E2g01_mS4gf<Q4]O2O2S4h!#4e+lQ1Af;Q1A!#4e0gf0!#ce%4^!#H-%!s\+!#SD$AQ4?!s]6<f0!sT4k!sH0;Q4?!tU%iO2!t3'!u2$jg01`JS4kQ4?g01a\S4l!#;g+g01beS4m!t|%2ig00SiS4nO1g003;S4oQ!s3&ZCQ1Af!$7l$[?S4pQ1A!s?$[]g00\AS4q!s8'\lS4rg00]KS4sQ4sg00]kS4tg00^oS4uQ!sQ&Q4rQ!sG$Q!sB$_SS4v!sB:`7S4w!$9k$alS4x!vC$F!t[$aES4yg00`b!s;$3O2S4zO4g00bOS4{O7Q!s|9Q!sw$Q4zQ4yQ!sx&KO2O4Q4{O7O7Q24Q4sO1Q!u#9!s|B!sv%OO2S4|!t/$z!t#&!t\Cg01ckg01dR!sn-TO2S4}Q19O3!tn+O8g00d[!ss,tO2S4~g00e=f0f2Q2kQ3Hg00fiS50!#3h%Hg00gIf0f2O2Q50O3dg00h5!t{%f1O3O4S51i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zY$9S52!su$L!$$$'f!$#{$f!$#v&!$BM$pB1!sT$3f0f<f;O2i2:7__arith!s~$:O2S54Q2i!zA$Q!zI-aS55!uk&!zE%!vsB|!xQ-!#R='!wU'~Q51!u_%!uS%!uJ%!$&2&!sU'f0!tb%S56O4O2O6!|s&3RO2S57Q4kf;Q54!#fS&!}R-Q57Q4j!}v%iO3S58eQ58!#@I'f!s<$eQ3@g01e5S59!#3~%3S5:g01eaS5;!#49&!t'+5:Q4i!#@E/^!#@E=_!#@G4!#@E+>!#@E&S!#@E'O!#@E%>O2S5<!$-k4!#@G&OOfAQ3Vf@Q25f?!#@EC!s+<JQ!#=a'!#:U$S5=Q3vQ4_O4Q4`Q!#9T&!#7u:!#j&<!#@\42!s8:[!#@X'5>!#@k35?!s95@!#@~%5@O2O3S5Ag01fhS5BQ59!#A-%2t!#@~+!si$!#wq+!#wi-!t?$!sA-!s\'2tO2!}H%C!#AT;!vG%!#<1%!#=y&4h!#=_%!v]8!#P94!#A;/5D!#;s3!#A;/5AO2S5E!#A;2ZO2Q5E!#A;25A!#A;@!uP$O4O2S5F!#A;-!s^$5F!#A;W_!yd,]Q2LO4S5G!#?8+4EQ3<!#\~$5H!#@t'^O2S5I!sI'!#?}0!#\r%O4S5J!#@tC35!#@t$5K!{2,L!wi03o!wa-!sj8!x3&Q!#@t'!#`F54;!#BY&5MO4S5NO4f@Q5D!#Ja4!#@w&3@Q59Q44Q4^O3Q4h!#A&2gTS5OQ3aQ3ZQ3dQ2sQ3d!y<$fO1S5PQ2uQ3dQ5P!{T%QO2S5RO2S5SQ!#Or7kO1S5TO2S5U!#O615U!#O60g01h\S5V!}y$~!#6V&aO2Q5R!#A]%5U!#OS+5S!s5&!#k<,iCS5Wg01ikS5Xg01jWS5YQ3aO1Q3b!u>$>Q5QO3O3O3S5Zg01k?S5[Q3aQ5Q!#6U-ZQ5U!#6U/_!#6U=`!#6W4!#6U+?!#6U&T!#6U'P!#6U%?O2S5\!$>D6!#6W$OOfBQ3VfAQ25f@!#6UO!{P2!#Ih-4gf=Q2Gf=!#;J,!#fc%a!zM$5IQ5JO4S5]Q25Q!yh;!#6j6!#6s-2!s8:!s>+!$L|%S5^!#6R4_!s95`!#6e&`!z7%ag01lGS5b!#mU5!sf$!#6G+!sA0^!sA&5QO3S5c!#6O/!uh%!vf0L!#6U55UO2S5d!}u-5MO4!vE$!#Po5!ug'2eO1S5!s'$!|X$!$Ot+2S5h!}f4!#6j0aO2S5i!#6j15DO2Q5i!#6j3a!#6jAc!#6j'j!#6j/aO1Q5j!#6jWN!#6j+KQ2T!#5'-4b!z=3>Q2Gf>!z=5PO!#mz+_O2S5k!wL:!#^L$!#5L$l!#P}B^!#7/%m!#8U+nQ4BQ5H!{R%!s\9!xW%!$;P+!#Q`%5o!#8a/4;!#8a'p!xp$AQ5h!#A=4!#6y&5ZQ5U!#_j05OQ42!#6i3oO1S5q!#6i&q!{X%rO2S5sO2S5tQ!#6i7tO1S5uO2S5v!#6i2v!#^y1!#6d142O2Q5s!#6d&v!#6d,t!s5&!#_9'5WQ5XQ5YQ42!#6U/r!#6U&wQ5[Q42Q5r!#6P-wQ5v!#6P/`!#6P=a!#6R4!#6P+@!#6P&U!#6P'Q!#6P%@O2S5x!$Mp8fEfDOOfCQ3VfBQ25fA!#6PC!ys5!yQ%!{?&EQ5d!#63%S5yQ5IQ!xt=!#6,E;!#6,9!s>+!$XA'S5!$TZ3S5{!s95|!#62&|!yX%}Q!#6,'!#nQ-!sa$!#6,+!sA0z!#6,&rO3S5~!#6,0!v=-!uv%!s2&o!#k[55vO2S60!|>&!vE&!#EY4!#5m/61!|Z4!#5m0}O2S62!#5m2hO2Q62!#5m3}!#5mA~!#5m&63!#5m/}O1Q63!#5mWV!#5m'32Q33!#3w-5K!#5m2?Q2Gf?!#5m+S6!t[$5O2S66O2!#4/$67!#5y'`O2S68!zW9!#^O%O4S69O4S6:!#5|BM!#5|$6;!#7g&S6<!#7j/5d!#7G%S6=Q!#7@'!sm3!xY%\!#65'!#Fy%6>!#Fy0<!#7g'O4fBQ61!#@r4!#62'wQ5v!#624O!#623xO1S6?!#62%6?!{X$6@O2S6AO2S6BQ!#627{O1S6CO2S6D!#6216D!#62AOO2Q6A!#62%6D!#62+6B!s5&!#625O!#62-6@!#62%6EQ5[Q4OQ6!#U3-6EQ6D!#62/a!#62=b!#644!#62+A!#62&V!#62'!$Yf%f!v<$F!$\~:fEOOfDQ3VfCQ25fB!#62C!z%/!y@/!xq260!#=Z+6G!xt9!#62B;!#629!s>/y!#5d'6!$uO46I!s95J!#62%6!#uH$6K!#62,!#nu,!sa$!#62,!sA/H!sA&6@O3S6L!#o8HV!|K&6DO2S6M!#3<3!~W$68Q69!#Q2$!vS&!#EG5;Q5fO1S6!#v[+2S6O!|p4!#6H/6KO2S6P!#6H161O2Q6P!#6H26K!#6H@!ui$!#6H$Q!#6H-!s^$6Q!#6HWD!#o8'3vQ3xO4!yp,5m!#6H2@Q2Gf@!#6H-RO2S6SO2S6TO2!#4B%U!#6H'aO2S6V!zg'!#5N0!#S{%O4S6W!#ULC2U!#6E%X!x%'S6Y!#8B/5d!#7n%Z!x=%!sm9!#6E$x!#6E'!#F7$!#80/60!#80'[O4S6\O4fCQ6O!#@j4!#6H&6EQ6D!#~@1:Q66!$Oy&sQ2yQ1TQ!$UA%!#we$6]O2S6^O2S6_Q!#6@32GQ6S!#he$6`O2S6a!#oc0Q6!#gy$!#6D,!$DX$T!#63$a!#o-72G!s^$!sJ$S6b!#o/'66O2S6cQ4kQ65g01m3S6df?Q64Q4mf?Q52Q53f0f@f?O2!#ga'6eQ4l!#<F+Q6eQ56O4O!#ez42GQ6c!tj+b!#7w+!sE/6^!sE46_!s5&!$Nt$66Q!$No'6]O3S6fO3S6gQ3BQ66Q6]!#81-gQ6b!#81/b!#81=!#835!#81+B!#81&W!#81'!$K:%fBO2S6h!$n3<OOfEQ3VfDQ25fC!#f>\DQ!#4g'!}[,!|v$6VQ6WO4S6iQ25Q!zk;Q2!$QB?!#835!#8<-E!#7g$!$Di46k!s95l!#85&l!{M%mQ2qQ2rQ!$$7+6O1S6n!#7},kO!#et71DQ6!$EE&6]O4S6o!#8@/6i!#3;B!#8F$a!~L'!#8C-!#3+%6[O4!vQ$!#GW4!#850p!~]4!#850mO2S6q!#852OO2Q6q!#853m!#85Ao!#85'r!#85/mO1Q6r!#85Wa!yX+4BQ4EO4S6s!#5}+6;!#882AQ2Gf!#r+-2S6tO2S6uO2Q2LO!#VO+bO2S6!#?g&!#7;1!#U4%O4S6wO4S6x!#f[B!#:%$S6y!#:+75d!#9X%z!{`%!xd?!$nJ&!#Y-760!#9r'!$?t$DQ6p!#Bg4!#fX,2rQ6TQ6fO3Q6a!#8:04e!sA$aO2S6|Q!#7q34gQ6tQ2GQ6t!#7w%}!vm%~!#7y2SQ!$$_<!s7%6}O2S70!#GA&~!$$j16`!sh5Q6t!$$k%!sU/!$$k/Q6SQ6`!tc$71!#8c+aO2S72Q4kQ6`Q4l!#:/$Q6df@Q6RQ4mf@!#8g'Af@!#8g,73Q4l!#>e+Q73!#8g%S7!#yd3Q!#y_V}!#yRIT!#yM,75!#yM/6TO2S76!uT$SQ7!#yN776Q7!w0%71O3S77eQ77!#::'|!s<$e!#le%!xp%3S78Q5;!x~'!sy+78Q71!#:+/c!#:+=d!#:-4!#:++C!#:+&X!#:+'!$In%fCO2S79!%%;<OOfFQ3VfEQ25fD!#K7Dx!#6^G70!#6^'!#::,!}X&6{O4S7:!|p9Q!#yLY!s>/7O1S7;!#9s%7<O1S7=!#:117!#ye47?!#:D%7!#R,$7@Q!#yM:7>!#:<;7<!sA%S7A!sD&!#:u'6n!s?%BO4S7!#yS<!#7&76~!#6a+6vQ6w!#GD$!vd&!#:G2!#Ka'eO1S7DO1S7!%FS+2S7F!#5,3!#:W/7@O2S7GO2S7H!#:Z0pO2Q7G!#:Z27@!#:Z&S7I!#:]87!#yi'7J!#:]-!sa$7J!sa$K!#:`TP!#:`+`Q4bO4S7L!#8S+6XQ3<Q2T!#:7,cO2S7M!zy:C!#9_$7N!#Le8!#YU$O4S7OO!%$%G!#FI+4gfBQ2GfB!#<'/7P!#8K$7QO2!|>'!#<x%!xq05d!#ji$7R!xl%!t@>6h!#@g5!u9&KQ60!#<i&7SO4S7TO4fEQ7F!#Eb4!#z^06uQ70O3Q6~!#z^2n9S7UQ5U!#LE0D!}:&V!#LM%7V!{`%WO2S7XO2S7YQ1!$KRY!s%]!%B{cS7ZO2S7[!#]R17[!#]R13Y!#9G%5UO2S7\Q7X!#9$$[!#L5+7Y!s5&3@g01o@S7]Q5U!#L:+7WO3S7^O3S7_g01olS7`Q5UQ7W!#99-_Q7[!#99/d!#99=e!#9;4!#99+D!#99&Y!#99'!$M<%fDO2S7a!%;P<OOfGQ3VfFQ25fE!#L?O!}d2!#EF0Q7PQ!|%%O2!}|'7MQ7OO4S7bQ25Q!{#;!#LIW!s828O1S7cO1S7d!xj%e!x}5f!s95g!#9;&g!{Y%hQ2qQ7]!#8Z21DQ!sd$!#{~8!t:$2O3Q7WO4S7i!#8z/!uq%!#4&C!zT$!#4~$j!#3\-!#3K&7SO4!v\$!}43;Q!#8{0k!~|4!#8{0hO2S7l!#LT17FO2Q7l!#8x3h!#LT@!ua$!#8u$m!#8u/hO1Q7m!#LTWX!#8r'5IQ5K!#6A-7N!z134gfCQ2GfC!#7O0nQ2GQ7n!#WU%!zO$33!#9M,dO2S7o!wU:`!wM&p!#8'7!#\]%!#7<$q!xI96y!#:~&!|=05d!#mS$7r!|$%!tM9!x|%9!#Bo5!sJ%5mQ60!#:y's!y+$FQ7k!#DA4!#8c&7_Q7[!#8X1215S7tQ5U!z7$S7!wl%!#8/&m!#61&S7v!#M8%!z5&~Q5T!#6+%!s_%w!w8%xQ!sP87Z!#6H$v!#Ku&mO2Q7xg022;S7yQ7ZQ5T!#5x$!s\'7\Q!s{'zg023NS7{!sq$w!#6H-z!ts$!#7D'u!s5&3@Q5X!uL&3S7|g024_S7}!u_'!sg,|Q1m!#71/e!#71=f!#734!#71+E!#71&Z!#71'!$D$%fEO2S7~!%F|<OOfHQ3VfGQ25fF!#71C!z-;7j!#B-'80Q6VQ!yx'!y5=!#I-B!#6k:!#3z';O1S8!#6C$82!#6V383!s954!#6i%84O2O3S85Q5BQ5X!#6N5!sd$!#6i8!t:$2O3Q7BO4S86!#6i0!v>4!v,%!}8+!#3D%mO2S87!#:B-!vF'!#@i5;Q7DO1S8!%eC+2S89!||4!#6c/85O2S8:!#6c2kO2Q8:!#6c285!#6c@!u[$O4O2S8;!#6c-!s^$8;!#6cWF!#6c+kQ5m!#4>-7p!#6c5DQ2GfD!#6c/8<Q2GQ8<!#6c/x!#6c,eO2S8=!tL7@Q2O!#6c$8>!#6$7!#[6%O4O4S8?!{[<!#8o%S8@!#8r/3<!#mt$8AO4Q!#85;!#6f$a!#I?>60!#8:%S8B!y7$GQ89!#An4!#6f'|Q1m!#\F07UQ5vQ7XO2S8CQ!#Gj~!#Gj5!%_saS8DO2S8E!#Ge18E!#Ge;vO2S8F!#Ge&8E!#7G+8C!s5&3@Q7]!v2$^O3S8GQ7`!s4$!#GM-8GQ8E!#7B/f!#7B=g!#7D4!#7B+F!#7B&[!#7B'!$Dm%fFO2S8H!%WB<OOfIQ3VfHQ25fG!#7BC!ze5!zT287!zT&I!zT%!yi=!#G5];Q7dO1S8JO1S8K!x@5L!s95M!#7=&M!#7=$N!#G$;!sd$!$4y8!t:$!#G$'8O!#7=/!}x;!}B28!%Q|'8P!#D&-!vO4!#G$4!#7C0Q!}Y4!#7C0NO2S8R!#7C189O2Q8R!#7C3N!#7CAO!#7C'S!#7C/NO1Q8S!#7CWL!#7C'68Q6;!#4s-8>!#7C5EQ2GfE!#7C0TQ2GQ8T!#7C-4E!#7C,fO2S8U!wU:W!wM&V!#HQ7!#WP%!#5n$W!#G$;!#9O687Q3xO4S8XO4Q!#8j;!#7@$~!#7@'!#@i&Y!#8r/60!#8r%S8Z!y/$HQ8Q!#B$4!#7C&8GQ8E!#7C1tQ5v!z5$S8[Q!#7C-!$Ci'S8\!#FT3u!#5E%!s_%!$nW$8^Q!sP88D!#5a$\!#F~&vO2Q8^Q7yQ8DQ5u!#Fy08FQ!sv'_Q7{!sg$!#{W-8_!ti$!#6S'[!s5&!#Ft%!uB$3S8`Q7}!uP'!sb,`Q1!$DR0g!#6S=h!#6U4!#6S+G!#6S&\!#6S'!$Dp%fGO2S8a!%fq<OOfJQ3VfIQ25fH!#6SD!yu:8P!yu/8XO4S8bQ8=Q!xy=!#FoE;!#Fo9;Q81O1S8cO1S8d!#6@4!#Vh48f!#6S&f!#6S$g!#Fj/!#68/e!#6S<d!#Fj/h!#6S0!v9-!ur%!s2&Y!#Fp6vO2S8i!#B3'!vA$!#?i=3SO1S8jO1S8kO1S8!#_q+2S8m!|s4!#6]0gO2S8n!#6]2QO2Q8n!#6]3g!#6]Ah!#6]'o!#6]/gO1Q8o!#6]WT!#6]+VQ6!#48/8V!#6]5FQ2GfF!#6]0pQ2GQ8p!#6]/b!#6],!uz$q!tL7@Q2E!#6]%r!#5z7!#UG%!#50$s!{f<!#8i687!#~U$8tO4S8uQ!#8/;!#<^$!%nI&!#Gn+vQ6vQ8A!y9&IQ8m!#A54!#6O'`Q1v!#Fl36D!#Fl%wQ!#Fl~!#Fl/!%{z]S8xO2S8y!#Fb2y!#Fb:6DO2S8z!#Fb'y!#75,w!s5&!#Fb$6D!#Fb%{Q7`!s4$!#Fb/{Q8y!#75/h!#75=i!#774!#75+H!#75&]!#75'!$Es%fHO2S8|!%w&<OOfKQ3VfJQ25fI!#75D!zM-!yu/!yN%!{$&NQ8i!#>_%S8}!y_;!#FbZ;Q!#FZ$~!x849!&#r3S91!#7,%9!#x2$92!#FZ;!sd$!$EI8!t:$!#FZ'93!#7,0s!#FZHy!#FZ&9!#C\/8tO4Q8UQ!vG+!#FZ5!#6{-95!}G4!#6{/92O2S96!#6{2mO2Q96!#6{292!#6{@!ua$O4O2S97!#6{-!s^$97!#6{V33!#6{+vQ7N!ut%!vi&r!#6{5GQ2GfG!#6{+S98O2S99Q2GQ99!#w6$9:O2S9;O2S9<O2!#4y$9=!#72'hO2S9>!wd:]!w\&?!#6O7!#Uk%O4S9!sL$A!#Fl;!#9A687!#F7$9BO4Q!#8\;!y6%!#W-'!#G]7i!#8a%S9C!y>$JQ95!#Az4!#7@'{Q8y!#Fi36D!zD$S9DQ!#7@-}!#Fi'9E!#F?26C!#Fi&!s_$FO!yt$GQ!sP88xO2O2!sB$!#Fi$}O2Q9GQ7yQ8xQ6C!#Fi1zQ!sv'HQ7{Q6C!s6%!#5v&9H!ti$!#6Z&9D!s5&!#Fi$!uB%3S9IQ7}!uP'!sb,IQ1}!#6Z/i!#6Z=j!#6\4!#6Z+I!#6Z&^!#6Z'!$DD%fIO2S9J!&-`<OOfLQ3VfKQ25fJ!#6ZC!yr;9!#@5/!ya'9CO4S9K!xy9!#FiB;!#Fi9;Q8cO1S9!#U{49M!s95N!#6Z&N!#6Z$O!#Fa0!#6?,!sd$!#6Z89L!#Fa-9P!$T}G!%PZ+}O2S9Q!#3V3!~[$9>Q9@!$+#$!vG&!#?l5;Q8kO1S9RO!#6b,S!|i4!#6b0OO2S9T!#6b195O2Q9T!#6b3O!#6bAP!#6b'U!#6b/OO1Q9U!#6bWx!$T}'7MQ7p!#4'-9?!#6b5HQ2GfH!#6b-VO2S9WQ2GQ9W!#6b%XO2S9YO2S9ZO2Q5mO4S9[!#6b'iO2S9\!ta7@Q2K!#6b%]!#5|7!#U5%O4S9^!$0v:9!#8}887!#8;%_!x^%!tM9!#6_$|!#6_&!#G_7i!#86'`O4S9aO4fKQ9S!#AO4!#6b&9I!~l$!$UF19<!$0#/2oQ!$/w$2o!|2%bO2S9cO2S9dQ1!$UF59Y!sQ$S9eO2S9f!$DK19;!$UF7!%}B%!sU+!$UF39;!sJ&S9g!$Ca'9<O2S9hQ4kQ9;Q6dQ99Q9:Q6dfGQ98Q4mfG!$Ca'HfG!$Ca,9iQ4l!#=&+Q9i!$Ca&9jQ4l!#=,$Q9jQ75O!$U`99h!u++g!$U`59hQ9c!sE49d!s5&!$HY$9<!$0L+9bO3S9kO3S9lQ3BQ9<Q9b!#8`-lQ9g!#8`/j!#8`=k!#8b4!#8`+J!#8`&_!#8`'!$Bx%fJO2S9m!&Ar4!#8b&OOfMQ3VfLQ25fK!#8`C!s+;3xQ!#5J&!~>-!}C$9\Q9^O4S9nQ25Q!{,;!#HJW!#9$'V!#8M$o!#8`4p!s95q!#8s&!$|U$9r!$U`/!#HO/p!#8s/!$BB-!t:$2O3Q9bO4S9s!#8s/!ua%!vP<!~^'9f!~^+!#8v,!#3>%9`O4!vI$!#HL4!#8h0t!~o4!#8h0rO2S9u!#8h2SO2Q9u!#8h3r!#8hAs!#8h'v!#8h/rO1Q9v!#8hV4E!yP,oQ8>O4S9w!#67+9]!#8k5IQ2Gf!&Dr,S9xO2S9y!}^$!$cP$S9zO2S9{O2S9|O2Q6;!#XX,jO2S9}!wa93!#M&&~!#8,7!#W=%O4S:0O4S:1!#HL;!#;-687!#:D$:2!|#%!tP8!y3&!&DB&!#I=8i!#:?&:3!y>$LQ9t!#C]4!$V#09ZQ9kO3Q9f!$V#39Z!zL$S:4Q1!$V#59{!vy${!#8X$:5O2S:6O2S:7!#8]2Y!$V&C!sd%8!#]8%!sh+!$V&&9e!$V&59{!$V&%!sU/!$V&09YQ9eO2O2S:9!#9G+!uJ$:Q4kQ9eQ4l!#:k$Q6dQ9WQ9XQ6dfHQ9VQ4mfH!#9P'IfH!#9P,:;Q4l!#?p+Q:;!#9P&:<!sx$WQ1TQ:<!#9P%S:=!$VIgxQ1A!#:-$!$VQG2o!$VQ,:>!$VQ/9ZO2S:?!u{$YQ:=!#;C34gQ:?Q::!w$%9O3S:@eQ:@!#;'&:4!s<$!$VQ&!yB%3S:AQ5;!yP'!sy+:AQ:9!#:u/k!#:u=l!#:w4!#:u+K!#:u&`!#:u'!$D\%fKO2S:B!&Uk6!#:w$OOfNQ3VfMQ25fL!#:uC!}};!}J2:8!}J'!~;-!~&':3O4S:C!}B9Q7@Q!$Sv=!#5H7:7!#4f+9}Q:0!#E`$!t1&!#8e2!#JZ'jO1S:DO1S:!$Ay-:F!~|4Q!$S`19t!$S`'7IQ!$RiU4b!#7q'8=Q8VO4S:G!#5=+9~Q3<Q6X!#7/,kO2S:H!w993v!#7/$:I!#6I7!#W:%O4S:J!$RiTQ4gfJQ2GfJ!#9<,:!yl$LQ2GQ:L!#9<$:MO2S:N!#5N%O!|0$!#:J-!w}087!wu$S:P!wx%!tY>9m!#>95!sJ%8rQ8i!#9['QO4S:RO4fMQ:F!#C+4!$S&09|Q:8O3Q:7!#I|3:7!$R}35O1S:S!#J+%:SO2O3S:!uk$UO2S:VQ1!#J+54gQ:NQ:OO2S:W!s\$S:XO2S:Y!#8X1:6!#J77!t6$2Q!sU+!#J73:6!sJ&S:Z!#7n':7O2S:[Q4kQ:6Q6dQ9{Q:5!s/$yQ9zQ6dfIQ9xQ4mfI!#7n'JfI!#7n-\Q4l!#>s+Q:\!#7n']Q4l!#>v$Q:]!#7n'^!s<${Q2oQ:^Q:>!#JV::[!uK+Z!#JV5:[Q:U!sE4:V!s5&!#=0$:7!#JV+:TO3S:_O3S:`Q3BQ:7Q:T!#6_-`Q:Z!#6_/l!#6_=m!#6a4!#6_+L!#6_&a!#6_'!$D2%fLO2S:a!&Em6!#6a$OOfOQ3VfNQ25fM!#JVO!~r2!}R/:WO2S:bO2!#3,&:HQ:JO4S:cQ25Q!{o;!#J[`2Q!&l-&S:!#|84:!#|84:!#|8&:!#|8$:g!#J`;:e!#J`;:!#|8&:TO4S:!#|80!uf%!#5$C:Y!#4>5!#4,&:QO4!vN$!#8y2;Q!#8i0i!#3^3!#J`/:gO2S:j!#J`1:FO2Q:j!#J`2:!#|'A:!#|'':k!#J`-!s^$:k!#J`V5K!#9m+UQ8rO4S:l!#6~+:I!#J`4Q4gfKQ2GfK!#8M-mO2S:n!}k$!$Sm$S:oO2S:p!s9$p!#8S%qO2S:rO2S:sO2Q7!&@6-lO2S:t!ww94!&[K%:u!#927!#[H%O4S:vO4S:w!#Jv;!#<I%!|R087!|?$S:x!|B%!tP8!yI&B!#@R5!so&?Q8i!#<D'y!yT$NQ:i!#A|4!#Jv0:bQ:_O3Q:Y!#Jv3:b!zb$S:zQ1!#Jv5:r!vy$r!#9?%{O2S:|O2S:}!#9D2W!#JvD!sd$~!#Jv&}!#Jv1:X!#Jv5:r!#Jv&}!#Jv::WQ:XO2O2S;0!#:-+YO2S;1Q4kQ:XQ4l!sL$SQ6d!#;c$!s/$LQ:MQ6dfJQ:KQ4mfJ!#:7'KfJ!#:7,;2Q4l!#?n+Q;2!#:7&;3!t%$LQ1TQ;3!#:7&;4!s<$NQ2oQ;4!#:7%S;5!#K=l:S!#K=J:S!#K=,;!%u70:bO2S;7!vB$WQ;5!#K=6;7Q;1!wG$;0O3S;8eQ;!%u8':z!s<$!#K=&!ya%3S;9Q5;!yo'!sy+;9Q;0!#;\/m!#;\=n!#;^4!#;\+M!#;\&b!#;\'!$HL%fMO2S;:!&Ey6!#;^$OOfPQ3VfOQ25fN!#K=Dw!#84H!$>u'!~Z-!~I':yO4S;;!}a9!#K=A!#5}7:}!#5,+:tQ:v!#H+$!t1&!#9B2!#9E$DO1S;<!#9J,;=!#3;3!#K52:i!#K5a5m!#8F+qQ9?O4S;>!#5T+:uQ3<Q7p!#7F,mO2S;?!w194!$dQ%;@!#6`7!#Y{%O4S;A!#K5WQ4gfLQ2GfL!#9i,;BO2S;CQ2GQ;C!#9i$;DO2S;E!s9$E!#9i$;FO2S;G!#5{$;H!#KK+!#;5%!x3087!x'$S;I!x-%!to>:a!#L<?i!#:0&;JO4S;KO4fOQ;=!#Cy4!#KK0:sQ:~O3Q:!#nI4:}!#KK/!#A_$!s/$O2O3S;LO2S;!|r$NQ1!#KC8;GQ;HO2S;O!s\$S;PO2S;Q!#8}2|!#KC7!t6$2Q!sU+!#KC4|!sJ&S;R!#8;+}O2S;SQ4k!sF$dQ:rQ:{!s/$pQ:q!s/$nQ:oQ6dfKQ:mQ4mfK!#8;'LfK!#8;-TQ4l!#?\+Q;T!#8;'UQ4l!#?_$Q;U!#8;'V!s<$pQ2oQ;V!#8;'W!s<$rQ:SQ;WQ;!%Et;;S!uj+R!#Kb5;SQ;M!sE4;N!s5&!#=t%}!#Kb+;LO3S;XO3S;YQ3BQ:}Q;L!#7+-YQ;R!#7+/n!#7+=o!#7-4!#7++N!#7+&c!#7+'!$H}%fNO2S;Z!&G:6!#7-$OOfQQ3VfPQ25fO!#KbO!#3G1!~#/;OO2S;[O2!#3Z&;?Q;AO4S;\Q25Q!|-;!#KbV!%2I3;]!s71O1S;!$gg$>Q;^!|K%_!#KK;!sd$2O3Q7AQ;LO4S;`!#8a/!u7%!#4~C;Q!#3~5!#3m&;JO4!uw$!#8o2;Q!#8g0a!#3F3!#K3/;_O2S;b!#K31;=O2Q;b!#K32;_!#K3@!u^$O4O2S;c!#K3-!s^$;c!#K3V6;!#9k'9>Q9]O4S;d!#6f+;@!#K37Q4gfMQ2GfM!#8K-eO2S;f!}?$f!#8K%gO2S;h!s9$!#z,$S;iO2S;j!s9$j!#8Q%kO2S;lO2S;mO2Q8>!#;%,nO2S;n!x595I!#;%%o!#907!#\x%O4S;pO4S;!$xW<!#<]%!|9087!{~$S;r!|%%!tP8!y_&:!#@^5!sJ%9~Q8i!#<X'!$o$$PQ;a!#B04!#KI0;[Q;XO3Q;Q!#KI3;[!zx$S;!%u[54gQ;l!vy$l!#9E%uO2S;vO2S;w!#9J1;O!#KIC!sd%x!#KI%!sh+!#KI&;P!#KI5;l!#KI%!sU/!#KI0;OQ;P!#:4$y!#:4'!uJ%zQ4kQ;PQ4lQ;OQ6nQ6d!#;i$!s/$EQ;F!s/$CQ;DQ6dfLQ;BQ4mfL!#:='MfL!#:=-{Q4l!#@0+Q;{!#:='|!t2$CQ1TQ;|!#:='}!s<$EQ2oQ;}!#:='~!s<$GQ:SQ;~!#:=%S<0!#Khl6n!#KhJ6n!#Kh,<1!#Kh/;[O2S<2!va$OQ<0!#Kh6<2Q;z!wf%yO3S<3eQ<!#;p+t!s<$!#Kh&!z$%3S<4Q5;!z6'!sy+<4Q;!$M40o!#;b=p!#;d4!#;b+O!#;b&d!#;b'!$MR%fOO2S<5!&BW6!#;d$OOfRQ3VfQQ25fP!#;bC!~c;!~03!%bX'!~y-!~h';sO4S<6!~$9!#KhA!#6Z7;w!#5L+;nQ;p!#H_$!t1&!#9w2!s%$3TO1S<7!#:#,<8!#3Z3!#Kh2;a!#Kha6X!#8{+\Q9~O4S<9!#5s+;oQ3<Q8V!#7e,oO2S<!w1:5k!#7e$<;!#7#7!#Zm%O4S<<!#KhZQ4gfNQ2GfN!#:F,<=O2S<>Q2GQ<>!#:F$<?O2S<@!s9$@!#:F$<AO2S<B!s9$B!#:F$<CO2S<D!#6X$<E!#K~+!#<$%!xI087!$+'$<F!xD%!u,>;Z!#Lo?i!#:e&<GO4S<HO4fQQ<8!#D=4!#K~0;mQ;xO3Q;w!#K~3;w!$[G$<IQ1!#K]8<DQ<EO2S<JQ7VO2S<KO2S<L!#992v!#K]77V!v9$!sU+!#K]3;v!sJ&S<M!#8O+wO2S<NQ4kQ;vQ6dQ;lQ;u!s/$jQ;k!s/$hQ;i!s/$fQ;gQ6dfMQ;eQ4mfM!#8O'NfM!#8O,<OQ4l!#@4+Q<O!#8O&<!#9[$fQ1TQ<P!#8O&<Q!s<$hQ2oQ<Q!#8O&<R!s<$jQ:SQ<R!#8O'S!s<$lQ6nQ<SQ<1O!#K|9<N!v1+M!#K|5<N!$]@&!sE/<I!s5&!#>O%w!$]@$<TQ3B!s4$!$]@-<TQ<M!#72/p!#72=q!#744!#72+P!|2%UQ1mfe!#75'!$N,%fPO2S<V!&C76!#77$OOfSQ3VfRQ25fQ!#KqO!#3P1!~0/<JO2S<WO2!#3c&<:Q<<O4S<XQ25Q!{y;!#pUb7c!#Kb%<Y!#Ku3<Z!s95[!#L0%<[O2O3S<\!#L0;!sd$!#pU8!t:$!$]`'<]!#9A/!uf%!#5^C<L!#4H5!#47&<GO4!vN$!#9O2;Q!#9G0^!#3h3!#LH/<\O2S<_!#LH1<8O2Q<_!#LH2<\!#LH@!u^$O4O2S<`!#LH-!s^$<`!#LHV7N!#:K+}Q:IO4S<a!#70+<;!#LH:Q4gfOQ2Gf!&]L,S<bO2S<c!}f$!%uy$S<dO2S<e!s9$e!#9'%fO2S<g!s9$g!#9'%hO2S<i!s9$i!#91%jO2S<kO2S<lO2Q8r!#;w,pO2S<m!xK968!#;w%n!#9h7!#^3%O4S<oO4S<p!#L^;!#=S%!|~087!$-`$<q!|n%!tP8!yu&5!#AT5!sJ%:uQ8i!#=N'!uO$fRQ<^!#B~4!#L^0<WQ7^O3Q<L!#L^3<W!{6$S<sQ1!#L^5<k!vy$k!#:F%tO2S<uO2S<v!#:K1<J!#L^C!sd%w!#L^%!sh+!#L^&<K!#L^5<k!#L^%!sU/!#L^0<JQ<!'~6$<x!#;5'!uJ%yQ4kQ<KQ4lQ<JQ7VQ6d!#<j$!s/$BQ<C!s/$@Q<A!s/$>Q<?Q6dfNQ<=Q4mfN!#;>'OfN!#;>-zQ4l!#A++Q<z!#;>'{!t;$>Q1TQ<{!#;>'|!s<$@Q2oQ<|!#;>'}!s<$BQ:SQ<}!#;>'~!s<$DQ6nQ<~!#;>%S=!#L}m7V!#L}J7V!#L},=!#L}0<WO2S=2!w$$JQ=!#L}7=2Q<y!x,%xO3S=3eQ=!#<q+s!s<$!#L}&!zG%3S=4Q5;!zU'!sy+=4Q<x!#<q/q!#<q=r!#<s4!#<q+QO1O2S=5Q1mff!#<q'!$R>%fQO2S=6!&IX6!#<s$OOfTQ3VfSQ25fR!#<qC!#3,:!~R3w!#9I'!#3C+!#32&<rO4S=7!~J9!#M$A!#7:7<v!#5n+<mQ<o!#Iw$!t1&!#:W22Q!'N`/=8!#3t3!#Lx2<^!#Lxa7p!#9S':HQ:uO4S=9!#65+<nQ3<Q9?!#8#,qO2S=!w%:6V!#8#$=;!#7A8!#\D$O4S=!#Lx^Q4gfPQ2GfP!#:v+O2S==Q2GQ==!%%^%S=>!s6$>!$\~&=?!s6$?!$9}&=@!s6$@!#mp&=!}f%S=B!#M#,!#<_$!xH087!x@-!u1><V!#Mm?i!#;'%O4S=CO4fSQ=8!#EE4!#Ly0<lQ<wO3Q<v!%Xp25gQ<v!&G03IO1S=DQ!&G0$=DO2O3S=EO2S=FO2S=GQ!#:#2g026nS=HQ4gQ=AQ=BO2S=I!#EP,!s%~!s%[!+9eE!s$iS=J!y?%K!#=$2u!#<>2=Hf0Q!sU%Q!sU+!#<>0=HQ<u!sJ&S=L!#<>+vO2S=MQ4kQ<uQ6dQ<kQ<t!s/$iQ<j!s/$gQ<h!s/$eQ<f!s/$cQ<dQ6dfOQ<bQ4mfO!#<>'PfO!#<>,=NQ4l!#D?+Q=N!#<>&=OQ4l!#DB$Q=O!#<>&=P!s<$eQ2oQ=P!#<>&=Q!s<$gQ:SQ=Q!#<>&=R!s<$iQ6nQ=R!#<>'S!s<$kQ7VQ=SQ=!#Pl8=HQ=M!vP+L!#Pl2!sE$g027L!s4$F!#@h%!sO/=G!s5&3@g0282S=T!{y$!&My$9Q=EO3S=UO3S=Vg028^!sD$d!s>$!#;C+VQ=L!#;C/r!#;C=s!#;E4!#;C+R!#7j$WQ1mfg!#;C'!$Rd%fRO2S=X!&Ni6!#;E$OOfUQ3VfTQ25fS!~o,S=Y!#Q9E!#7i1!#6I-=IO2S=ZO2!#7|&=:Q!#74&!#46:!#Q6B!s;+;!#Q?3!s>/!&Mz,S=[!|l5\!s95]!#Q@%=]!#4j$^g029gQ=T!#Q#5!sf$!#QB8!t<$2O3Q=EO4S=_!#=[;!vW8=K!vL?!#U{5!#Pm/=^O2S=`!#Pm1=8O2Q=`!#Pm2=^!#Pm@!u1$O4O2S=a!#Pm-!s^$=a!#PmV8>!#>@+tQ;@O4S=b!#:y+=;Q3<Q9]!#>@,rO2S=c!sw7!%VC$!si$d!#<&8!#aN$O4S=e!#>@aQQ2GfQ!#>@0fQ2GQ=f!#>@'g!s6$g!#>@'h!s6$h!#>@'i!s6$i!#>@'j!#>@%kO2S=l!#=U&!#AO%!y0087!y$-!u4>=6!#EE5!sJ%;oQ8i!#AG%O4S=mO4!#Fo9!#>C,=TQ=ZQ=UO3Q=K!#>C'kQ!ze'!#Ig%UQ=KO3g00P_!sA$5!vh$^Q1_ft!#5#=uft!#5'2!#5#+T!#oC&i!#4|'!$<K%fTO2!&8S6!#4}$OOfWQ3VfVQ25fU!#I>=!ziEV!zi+;?Q;oO4S=n!wG,=d!zi$~!zi-sO2S=!%e'97M!xM>!#Uf$O4S=p!zfbRQ2GfR!zf1q!z6$q!zf+r!s6$r!zf+s!s6$s!zf+t!s6$t!$2R&!#e[$!z]+!}l%!}i087!}i'!}_;!z]&X!#Fh?i!}d&O4S=uO4!#:18O4!#AC$g02:SQ1_fs!yx>!yv4fk!yx,S!yx'h!yx+!$W{%fSO2!yv;fWOOfVQ3VfUQ25fT!yxS!#5D1!v7&5O2!va-!#4\&!}[=g02;[!ui/!t;:!zn1!t;&WO2!zv'=oQ!z1'!w9=Q!#>D+Q=l!~^$`!#T?=!#T0/Q=lfbQ!#T#W2O4O5!#Bp+4gQ=jQ=kO2!#C?%f0O6i2;1HpB212;ODi2<3sfE!s5$<OD!s-~!s-~Q2IQ4kf8Q4mf8!#G}'9f8!#G}+!#FM$^Q!+F%>2;f=Q3V!+D{D2hO4eO:i2=3CLZ!s;$=i2>3CSR!s3$>f1f0O2n200100001012!s/$0!#\-$;i2?4RIMG!sT$?i2@2M!}Y%@i2A3MSB!s3$Ai2B2ms!s2$!s8%2i2C2fc!s2$Ci2D1F!s1$Di2E2t6!s2$Ei2F2t5!s2$Fi2G2t!t$%Gi2H2t!u@%Hi2I3s1!'I3$Ii2J3s10!s3$Ji2K2s9!s2$Ki2L2s8!s2$Li2M2s7!s2$Mi2N2s!t<%Ni2O2s!t<%Oi2P2s!t<%Pi2Q2s!t<%Qi2R2a!sb%Ri2S2a!sb%Si2T2a!sb%Ti2U2a!sb%Ui2V2a!sb%Vi2W2a!w>%Wi2X2a!u'%Xi2Y2a!u&%Yi2Z2s!s>%Zi2[2s!s>%[i2\2t!sb%\i2]2t!sJ%]i2^2t!sJ%^i2_2tp!s2$_i2`2g!s2%`i2a2s!s2%ai2b2ra!s2$bi2c3RN!x#%co").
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
    (INS : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 nsec)])
    (SRT : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 sorted)])
    (JST : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats])
    (JBS : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl])
    (MTX : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])
    (JGL : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob])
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
    (CXI : AddrA.img_hi <= ctx)
    (TIC : 4096 <= t /\ (t + 4096 <= AddrA.img_lo \/ AddrA.img_hi <= t))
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
    (PA0a : AddrA.img_hi <= PA)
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
    (HWL : Forall (fun iv : Z * Z => (iv.2 <= AIMG_LO \/ AIMG_HI <= iv.1) /\ (iv.2 <= ctx + 152 \/ ctx + 160 <= iv.1) \/ (addr! (AddrA.d__ZN6__asanL8instanceE + 0x58)) <= iv.1 /\ iv.2 <= (addr! (AddrA.d__ZL11ioctl_table + 0x1908))) [(bv_unsigned sp - 496, bv_unsigned sp)])
    (GNM : rw_cells asegs m3 (addr! (AddrA.sec_got_lo + 0x48)) [C8 (Z_to_bv 64 (AddrA.d__ZN11__sanitizer22SecondaryAllocatorNameE))])
    (NAME : rw_cells asegs m3 (AddrA.d__ZN11__sanitizer22SecondaryAllocatorNameE) [C8 (Z_to_bv 64 (addr! (AddrA.sec_rodata_lo + 0x9193)))])
    (TI : rw_cells asegs m3 (AddrA.d__ZN6__asanL14tsd_key_initedE) [C1 (Z_to_bv 8 1)])
    (TK : rw_cells asegs m3 (AddrA.d__ZN6__asanL7tsd_keyE) [C4 (Z_to_bv 64 0)])
    (T88 : rw_cells asegs m3 (addr! (AddrA.d_builtin_tls + 0x70)) [C8 (Z_to_bv 64 (AddrA.d___pthread_tsd_main))])
    (TSD : rw_cells asegs m3 (AddrA.d___pthread_tsd_main) [C8 (Z_to_bv 64 ctx)])
    (I64 : rw_cells asegs m3 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 PA); C8 (Z_to_bv 64 PA)])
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
    (AHIa : AddrA.img_hi <= a)
    (AHIb : 17594333495296 * kA <= a)
    (AHIc : a + ms <= 2147446784 + kA * 18446744073709551616)
    (AHId : a + ms <= ATOP)
    (NSB : nsec < 1048576)
    (CW : Z)
    (ECW : boxed (CW = (if nsec =? nres then 131072 else 0)))
    (CWF : 0 <= CW <= 131072 /\ 8 * nres + CW <= 8388608)
    (SZ8 : size mod 8 = 0)
    (SZP : 0 < size)
    (SH1 : 2148267008 <= shad a)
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
    (MUA : munch [(bv_unsigned sp - 496, bv_unsigned sp); (a, a + ms); (shad a, shad a + ms / 8); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168); (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)] m m3)
    (WMA : wmono asegs m m3)
    (SHU : rw_cells asegs m3 (shad a + 512) [CB (Z.to_nat (size / 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (size / 8)))])
    (K1 : a <> 0)
    (PCB : poison_cells m3)
    (Q1 : rw_cells asegs m3 (addr! (AddrA.sec_got_lo + 0x40)) [C8 (Z_to_bv 64 (AddrA.d__ZN11__sanitizer14PageSizeCachedE))])
    (Q2 : rw_cells asegs m3 (AddrA.d__ZN11__sanitizer14PageSizeCachedE) [C8 (Z_to_bv 64 4096)])
    (Q4 : rw_cells asegs m3 (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x104)) [C1 (Z_to_bv 8 0)])
    (Q5 : rw_cells asegs m3 (addr! (AddrA.d__ZN11__sanitizer21common_flags_dont_useE + 0x90)) [C8 (Z_to_bv 64 0)])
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
    (MUz : munch [(t + 2872, t + 2888); (a, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2ac)))] x32 m3)
    (WMz : wmono asegs x32 m3)
    (STATS : u64arr asegs m3 (t + 2800) (upd (upd sj (Z.to_nat 9) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 9) sj (Z_to_bv 64 0)) + 1))) (Z.to_nat 10) (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 10) sj (Z_to_bv 64 0)) + ms))))
  , evtF asegs RNG' (fun ms' : machine_state => implS asegs RNG' (K a) (epostF Q) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x29) TEmpty) (Some x23) TEmpty) (Some x17) (TNode TEmpty (Some (Z_to_bv 64 (a + 4096 + size))) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 size)) TEmpty) (Some (Z_to_bv 64 4096)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x128)))) (TNode (TNode (TNode TEmpty (Some x25) TEmpty) (Some (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)))) (TNode TEmpty (Some (Z_to_bv 64 (a + 4096))) TEmpty)) (Some x15) (TNode (TNode TEmpty (Some (Z_to_bv 64 (a + 4096 + size))) TEmpty) (Some (Z_to_bv 64 (bv_unsigned (nth (Z.to_nat 10) sj (Z_to_bv 64 0)) + ms))) (TNode TEmpty (Some x27) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some x24) TEmpty) (Some (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2b0)))) (TNode TEmpty (Some (Z_to_bv 64 7)) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 a)) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x26) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -96))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 ms)) TEmpty) (Some (Z_to_bv 64 (a + 4096))) (TNode TEmpty (Some s10) TEmpty)) (Some x16) (TNode (TNode TEmpty (Some (Z_to_bv 64 (ms + a))) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x28) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x15c))) fc None m3 (seg_rom asegs)).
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
  snapshot [(bv_unsigned sp - LARGE_STACK, bv_unsigned sp); (a, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0)));
            (PA + 8 * nsec, PA + 8 * nsec + 8); (PA + 8 * nres, PA + 8 * nres + CW)]%Z MUr WMr.
  snapshot [(a, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2ac)))]%Z MUq WMq.      (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  step. if_cases K7; zify_cond K7. { exfalso. clear -K7 MSB. lia. }                 (* [comment removed for export] *)
  (* [comment removed for export] *)
  zstep. step. zstep. step.                                    (* [comment removed for export] *)
  apply (mtx_to_C4 _ 0 ltac:(clear; lia)) in MTX.
  assert (AMO : amo_aligned AW (Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8))) = true) by (apply amo_alignedW_intro; [clear; lia| reflexivity]).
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
         | |- rng _ AddrA.img_lo _ => exact RIMG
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
    replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x45c)))) with (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0x45c)) : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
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
                         ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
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
                         ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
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
  a0 = Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x40)) -> a1 = Z_to_bv 64 (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2b0)) ->      (* [comment removed for export] *) a2 = Z_to_bv 64 size -> a3 = Z_to_bv 64 8 ->
  1 <= n <= AREQMAX -> is_primary n = false ->
  large_cells ctx t PA m ->
  (* [comment removed for export] *)
  sclr ctx 65536 -> ctx + 4096 <= ATOP -> sclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  u64arr asegs m (t + 2800) sj -> length sj = 46%nat ->
  (* [comment removed for export] *)
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)) [C8 (Z_to_bv 64 nres); C8 (Z_to_bv 64 nsec)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x80)) [C1 (Z_to_bv 8 sorted)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x88)) [CB 32 jstats] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0xa8)) [CB 512 jbsl] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2c0)) [CB 16 jglob] ->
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
  assert (HWL : Forall (fun iv => ((snd iv <= AIMG_LO \/ AIMG_HI <= fst iv) /\ (snd iv <= ctx + 152 \/ ctx + 160 <= fst iv)) \/ ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x58)) <= fst iv /\ snd iv <= (addr! (AddrA.d__ZL11ioctl_table + 0x1908))))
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
       | |- rng _ AddrA.img_lo _ => exact RIMG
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
  assert (SHR : (addr! (AddrA.img_hi / 8 + 0x7fff8000)) <= shad a /\ shad a + ms / 8 <= 0x10007fff8000 /\ shlen ms = ms / 8 /\ shlen 4096 = 512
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
  replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0xbc)))) with (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm + 0xbc)) : word) by (symmetry; apply ret_pc_even; [clear; lia|reflexivity]).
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
                          ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x70)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2d0))); (t + 2800, t + 3168);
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
       | |- rng _ AddrA.img_lo _ => exact RIMG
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
       | |- rng _ AddrA.img_lo _ => exact RIMG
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
       | |- rng _ AddrA.img_lo _ => exact RIMG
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
  snapshot [(t + 2872, t + 2888); (a, a + 32); ((addr! (AddrA.d__ZN6__asanL8instanceE + 0x2a8)), (addr! (AddrA.d__ZN6__asanL8instanceE + 0x2ac)))]%Z MUz WMz.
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
