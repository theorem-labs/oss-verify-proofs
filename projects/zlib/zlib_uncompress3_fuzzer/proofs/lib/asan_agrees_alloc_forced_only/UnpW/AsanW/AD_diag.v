(* reloc-zl14c 1127af42a70b050bbe0d40b3d938909d *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr SysStep Image FP ITree Nodes Decode Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import FmtFp Printf_model Printf_mlib Printf_pieces Printf_fmts F_fmt_fp_lib DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg RtCells Stdio_kit Stdio_kit2 F_syscalls StdioFiles MonadF MonadF2 Strnlen_iface F_printf_iface F_fwritex_stderr F_stdio_flush F_vfprintf F_vfprintf_stderr Printf_bridge Stdio_iface F_fwrite I_printf_formats I_printf_icpt I_fwrite AProto ABase ADriver_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_diag () := KReplay.lz_vm "#%5\C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI:!t5tUnpW5AsanW9Stdio_kit6region00I!uMuSpec6Driver8diag_msg00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6opt!w,%!uQ=Z00C!xc~W>F_!yp$f_iface<stderr_wfile!u/25Logic2eq00C!wu@7Z_to_bv!wx>Z02C!t+78eq_ind_rC<!uk~7AD_diag7CANSEC17F!uz%:a!zP$args!uXA;bv_unsigned!~Yu3Lib5Frame3stk!xm~nW4AImg5asegsC56Stdlib6ZArith6BinInt1Z2le!sB<3subC;!wq~!wq3>AFPRINTF_DEPTH!#6vy6Shadow5KHIGH!v7>t!v7=pow!x$~nW:StdioFiles9ssp_cells!zJy3Mem7mem_inv!t0y2FP4frm!#5A~!#:~/ashenv!t<~!t<0rclean!t<~!t</4r_lo!t:~!t:2hi!t:~nW=A!#>i$!#:<$:rodata_sh0!#BO~F3rng!uM~nW6MonadF4rng!{Z~!{Z04r!uK~!uK$!wr14RFMT!vc~!vc+6implAM!#BD;4unit0!yGw!#FI,6s_diag!#@D~!#@D;Baf!#CI%diag_post!#7Lx6MState2MS!#A&~3mkR!#?9~!#?938!#?9&K!#HwB2!unu6Common8PropExec7seg_rom!|H~!|H+?!|H%_from_evt!#6RzStepF<sf_evtF_stepI!#Mz9?!s<2>Riscv!sE+=machine_state00K!#PDC1!#I>@D!#Kp%_obligation_1K!#Og?5Instr5instr03!#LQ?1K!#MW:1!z%D1C!vAY:fetch_word!#5h<bool!#SW-!sF82!tPZ8is_ecall!tN=prod00I!w-M!tz>!sr$1!#TcADecodeC:d!s-$_any!#4px8!{Q$ast8sf_cong!yc<!vcB>!{P'result!{-C6bv_add!#WaH4sext!uv~Fast7sf_btgt!{h84True01!#CI~F4evtF!z@=list00K!#]u~!#]u,1!#Y@73and!#Z|~anW@I!#Z|&formats9FMT_USAGE!#Z{9x!#A`v!#PS&8bytes_atC!w_;3app!#<S{<F_fmt_fp_lib2zbK!y5A2!vA,5Lists7ListDef6Forall00!#UT;6modulo!#Ut<opp!sC=add!#F+zPrelim7zlength!w0|5FmtFp7INT_MAX!z%9or!{c~!#Xp1;GLOBALS_TOP!#N-~!#N-,5inreg!x6z5!t5$>!#f'%!#Iu%!t:~io<pieces_usage!#es~!#es=!#LU&s!zv|;P!#6+%m!#6%%!ue%!#S<~=!#7I'icptC!uZ'i_pre!tM&!#3/:>pow_pos_nonnegI!#<Z<!#4X<:pow!sf&!#5eA1I4!sj&9micromega:ZM!s1';!t#%!v=$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01K!t8L!sQ77EnvRing5PExpr03!sIE!t?E3Op2!#K@-!wt3unit01!um<8B!u#&C!x>@CZ!sT$Checker_sound!#JPA1!sxA=!sx0C!xr<4find!#r|76!#r|$!#n/~!#n/4forall_range_b!u,+!#>Q$4List7!sI%b!#@d;4andb!#>-<le!sC?tb!#5E{=!#5E%!#8&$Cp!s4/!#4&$!#GH~!#GH-2!#G,~!#G,4<FMT_CANTOPEN!#;~~oB!vl&cannot_open!#:\~!#:\'?FMT!tC0!#:b~!#:b0F!#:b0cant!um~!{+3I!{+1!uy-!{2~!{203!{2~!{26;FMT_READERR!{1~ioA!vq&read_error!{0~!{0,>FMT!tB/!{/~!{/2E!{/1readerr!{-~!{-/H!{-1!uw,!{,~!{,04!#<q79False_ind!tV~!tV05!|]~!|]6:FMT_TOOBIG!#N{~o>!xG&too_big!#hvA!$36,_in!#?s$!sYA:bv_modulu!$+Dy4Step8rw!$,P$I!t2x5Cells4cell!#`<v!t131!t1~!t1&4!#V}~!#V},9appW_cons!#H759SatDivModCZ_mod!#Og%!#On'!#I<>!#ON/2!#KsC5Psatz06!sOK2!#K&;3nat!sEC1!u2N1!#QZ?3!sD@2!#QZE8!#ORD2!sIE4!t8F6!sJF3!#4{u!$;0,4KLOW!{A~!{A/8!{A$nil!$/`~!$/`-appW!$/`~!$/`1>!$4T+_fmt!x#~dow<s!s,$_bytes!#;7y9AsanEmbed4shad!uGz!#rV$8rng_sub'!uB~!uB%6ASHOFF!#Th<div!#6zBdiv!#6z0!st<7div_mo!#Xf83no!$Dx=mul!sC<=mod_pos_bound!sMAneg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#<`w9LiaTuning9zify_done!#8iM3!#:LJ5!sOK7!sOK4!#8a=3Pol!$+i-!$,I5!u0E3Op2!u-8!#9$2!sJG7!t=I!#dHE5!#i475False00!#5Z~ow8shad_div!#4H~F8evtF_cut!#Qx~!#Qx1=!#Qx+mid!tG~!tG3D!#SA0toobig!~Jy!$>4$5munch!t0~e5wmono!#J@~!#J@$5!zD~cF9!zD$done!#Wn{8DrvAgree?m!sP$_of_!wdz!t@36!t@%!xu~e7outside!#5tE1!#Ew~!#Ew,@!$W5$_transport!tF~!tF/Aashsafe_cons_high!tG~!tG/;!tG'!#I{~!#I{0@!$Y{$!w&~!w&/!#J/0@!#J/-ram!$&^~!$&^<=!$&^'cor!#3D|!#fy-;FMT!#^_&I!t?{<!t?&model4parg!#\Yv!t;=!#mE~!$4s/:file!$ff%!#I_:4la!#}}3!$=q+!$KW83and!$Blv!#9E3!#bJ&_!#84%!$<+;of_na!#Jyy!#=A$:!tW%size!#OJ5;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!$uy8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#`k?!$>+~nW:F_syscalls7got_ssp!t>~!t>09ssp_guard!~i~!~i'_kit2<fmt_!$Gs'!|6yImage:ro!t6&b!#OjD7!uu~!%$837args_ok!xS~!xS$v!#;|%8VF_FRAME!#v6~!#v6-6!t7~!t707!$i+~!$i+Jstmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac is_zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac lit_frames :=
  repeat match goal with
  | H : context [(bv_unsigned ?sp + ?a - ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a - ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a - b)%Z in replace (bv_unsigned sp + a - b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp + ?a + ?b)%Z] |- _ =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp + ?a + ?b)%Z] =>
      is_zlit a; is_zlit b; let v := eval vm_compute in (a + b)%Z in replace (bv_unsigned sp + a + b)%Z with (bv_unsigned sp + v)%Z by lia
  | H : context [(bv_unsigned ?sp - ?a)%Z] |- _ =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z in H by lia
  | |- context [(bv_unsigned ?sp - ?a)%Z] =>
      is_zlit a; let v := eval vm_compute in (- a)%Z in replace (bv_unsigned sp - a)%Z with (bv_unsigned sp + v)%Z by lia
  end.
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

Section CANSEC1. Context {rc : runConstT}.
Definition AFPRINTF : Z := 0x4d9d8.      (* [comment removed for export] *)
Definition AFWRITE : Z := 0x4d9c0.       (* [comment removed for export] *)
(* [comment removed for export] *)
Definition AFWRITE_DEPTH : Z := 2368.
Definition AFPRINTF_DEPTH : Z := 5664.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Fwrite.
  Context {St : Type}.

  Definition afwrite_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wfile0 m'
      /\ ssp_cells m' canary
      /\ st' = st.

  (* [comment removed for export] *)
  Definition afwrite_diag_stmt : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word) (A : Z) (s : list Z),
      stderr_wfile0 m ->
      bytes_at asegs m A (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
      a0 = Z_to_bv 64 A -> a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 RSTDERR ->
      0x10000 + 64 <= A -> A + zlength s + 64 <= 0x22740 ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFWRITE_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m ->
      ashenv m -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rrng RNG RFMT ->
      implAM RNG (stderr_fwrite s : M St unit) st
             (afwrite_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFWRITE) fc None m (seg_rom asegs)).

  Theorem afwrite_diag_proof : afwrite_diag_stmt.
  Proof.
    unfold afwrite_diag_stmt. intros until s. intros SF BY HF LEN -> -> -> -> ALO AHI ST LO KH SPHI SSP MI ENV ROD RGstk RGimg RRF.
    unfold AFWRITE_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & _).
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite zb_length in AB. unfold zlength in *.
    unfold AFWRITE. ienterF.
    (* [comment removed for export] *)
    zs.
    (* [comment removed for export] *)
    eapply evtF_cut.
    { eapply (fwrite_i_pre RNG); first [exact MI | exact ST | lia | exact KH | exact Hini | exact Hrfw | exact RGimg | exact RGstk]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & STM1 & FR1 & INI1).
    apply evtF_done.
    (* [comment removed for export] *)
    pose proof (magree_of_munch asegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, a < bv_unsigned sp - 2144 -> outside [(bv_unsigned sp - 2144, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    assert (SF1 : stderr_wfile0 m1).
    { destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia]. }
    assert (BY1 : bytes_at asegs m1 A (zb s)).
    { eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite zb_length in Ha; lia]. }
    assert (SSP1 : ssp_cells m1 canary).
    { destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]). }
    (* [comment removed for export] *)
    eapply implAM_post_evt.
    { eapply (fwrite_diag_proof (St:=St) RNG) with (lo := lo) (s := s); first
        [ exact towrite_proof | exact SF1 | exact BY1 | exact HF | reflexivity | exact ST1 | exact SSP1 | exact MI1 | exact RGimg | idtac ];
        rewrite ?unsigned_lit by lia; unfold zlength, FWRITE_DEPTH, GLOBALS_TOP;
        first [ exact BY1 | exact ST1 | reflexivity | lia | eapply rng_sub'; [exact RGstk | lia] | eapply rng_sub'; [exact RGimg | lia] ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SF2 & SSP2 & ->).
    rewrite ?unsigned_lit in MU2, ST2 by lia. fix_ret.
    (* [comment removed for export] *)
    pose proof (magree_of_munch asegs _ _ _ MU2 WM2) as AG2.
    assert (OUT2 : forall a, (bv_unsigned sp - 2128 <= a /\ a < 2^47) \/ (a < 0x67e000 /\ ~ (RSTDERR <= a < RSTDERR + 232)) ->
                             outside [(lo, bv_unsigned sp - 2128); (RSTDERR, RSTDERR + 232)] a) by (intros a Ha; cbn; lia).
    assert (FR2 : rw_cells asegs m2 (bv_unsigned sp - 56) [C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_magree; [exact AG2 | exact FR1 | intros a Ha; apply OUT2; cbn in Ha; lia]. }
    assert (STM2 : stk asegs m2 (bv_unsigned sp - 2128) (bv_unsigned sp - 56)).
    { eapply stk_transport_disjoint; [exact STM1 | exact MU2 | exact WM2 | cbn; lia]. }
    (* [comment removed for export] *)
    assert (MU02 : munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m2).
    { apply (munch_trans _ m m1 m2).
      - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    pose proof (wmono_trans _ _ _ _ WM1 WM2) as WM02.
    assert (AW : appW [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)]) by solve_appW.
    xport_env ENV MU02 WM02 as ENV2. pose proof (rodata_sh0_frame _ _ _ ROD MU02 WM02 AW) as ROD2.
    pose proof ENV2 as (Hgot2 & _ & Hshb2 & _ & Hlay2 & _).
    pose proof (rodata_sh0_rclean _ ROD2) as RCF2. destruct (rclean_shclean _ _ RCF2) as (UNP2 & _ & _ & APB2). cbn [r_lo r_hi r_rlo r_rhi RFMT] in UNP2, APB2.
    destruct ROD2 as [_ WRF2].
    (* [comment removed for export] *)
    eapply evtF_cut.
    { eapply (fwrite_i_post RNG) with (lo := lo) (res := 1) (size := Z.of_nat (length s)) (N := Z.of_nat (length s)) (RLO := 0x10000) (RHI := 0x22740);
        rewrite ?unsigned_lit by lia;
        first [ exact MI2 | exact ST2 | exact STM2 | exact FR2 | exact Hgot2 | exact Hshb2 | exact Hlay2 | exact WRF2 | exact RGimg | exact RGstk
              | reflexivity | idtac ].
      all: first [ lia | exact KH | unfold KEND; lia
                 | eapply app_blk_sub; [exact APB2 | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNP2 | lia | lia]
                 | unfold rrng, RFMT in RRF; cbn [r_rlo r_rhi] in RRF; exact RRF ]. }
    cbv beta. intros ms3 PO3.
    destruct PO3 as (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 & ST3).
    rewrite ?unsigned_lit in MU3 by lia.
    pose proof (magree_of_munch asegs _ _ _ MU3 WM3) as AG3.
    assert (OUT3 : forall a, (bv_unsigned sp - 2128 <= a \/ a < lo) -> outside [(bv_unsigned sp - 2208, bv_unsigned sp - 2128)] a) by (intros a Ha; cbn; lia).
    apply evtF_done. unfold afwrite_diag_post.
    do 15 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m2 m3); [exact MU02|]. eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM02 | exact WM3]|]. split; [exact MI3|]. split; [exact ST3|].
    split. { destruct SF2 as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG3 | exact Hc | intros a Ha; apply OUT3; cbn in Ha; lia]. }
    split; [| reflexivity].
    destruct SSP2 as [G1 G2]. split; (eapply rw_cells_magree; [exact AG3 | eassumption | intros a Ha; apply OUT3; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
  Qed.
End Fwrite.

Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Fprintf.
  Context {St : Type}.
  Hypothesis HSTRN : strnlen_a_stmt.     (* [comment removed for export] *)

  Definition afprintf_diag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (lo : Z) (canary : word) (m : amem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch [(lo, bv_unsigned sp); (RSTDERR, RSTDERR + 232)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ stderr_wfile m'
      /\ ssp_cells m' canary
      /\ st' = st.

  (* [comment removed for export] *)
  Lemma afprintf_core : forall RNG (rstk : region)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x13 x14 x15 x16 x17 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m1 : amem) (st : St) (A : Z) (fmt : list Z) (args : list parg) (ps : list (list Z)) (r : Z)
      (lo : Z) (canary : word) (j32 : list byte),
    let q := bv_unsigned sp - 112 in
    munch [(bv_unsigned sp - 2432, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo q ->
    rw_cells asegs m1 q [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    a0 = Z_to_bv 64 RSTDERR -> a1 = Z_to_bv 64 A ->
    stderr_wfile m1 -> ssp_cells m1 canary -> frm0 fc ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x22740 ->
    bytes_at asegs m1 A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    args_ok RSTDERR (q - 352) 80 RNG m1 lo q (q - VF_FRAME) [a2; a3; a4; a5; a6; a7] args ->
    printf_pieces fmt args = Some (ps, r) -> fp_calls (length fmt) fmt args = [] ->
    (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
    ashenv m1 -> rclean m1 rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m1 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
    implAM RNG (stderr_fprintf ps) st (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
           (MS (mkR (Z_to_bv 64 0x5127c) (Z_to_bv 64 q) gp tp t0 t1 t2 a1 a0 a0 a1 (Z_to_bv 64 (bv_unsigned sp - 48)) x13 x14 x15 x16 x17
                    (Z_to_bv 64 (bv_unsigned sp - 48)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0xc2cec) fc None m1 (seg_rom asegs)).
  Proof.
    intros until j32. cbv zeta.
    intros MU1 WM1 MI1 ST1 FR1 -> -> SF1 SSP1 FRM ALO AHI BYF HFF P1 AOK PP FPC LO KH SPHI ENV1 RCS1 RSlo RShi ROD1 RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BYF) as AB. rewrite zb_length in AB. unfold zlength in *.
    (* [comment removed for export] *)
    unfold stderr_fprintf.
    apply (implAM_mono RNG _ st (fun _ st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms'));
      [| intros [] st' ms' H; exact H].
    apply (stderr_bridgeA RNG ps [] st (fun st' ms' => afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st tt st' ms')).
    (* [comment removed for export] *)
    pose proof (vfprintf_stderr_proof (St:=St) fwritex_stderr_proof stdio_write_flush_proof HSTRN) as VF.
    unfold vfprintf_stderr_stmt in VF. cbv zeta in VF.
    (* [comment removed for export] *)
    pose proof FR1 as FR1'.
    apply (proj1 (rw_cells_app asegs _ _ [_;_;_;_;_] _)) in FR1'. destruct FR1' as [FRlo VAC]. cbn [cells_size csize Nat.add app] in VAC.
    replace (bv_unsigned sp - 112 + Z.of_nat 64)%Z with (bv_unsigned sp - 48)%Z in VAC by lia.
    pose proof (rw_cells_bytes_at' _ _ _ _ VAC) as VAA. cbn [cells_bytes cbytes] in VAA.
    change (le8 a2 ++ le8 a3 ++ le8 a4 ++ le8 a5 ++ le8 a6 ++ le8 a7 ++ []) with (u64s [a2; a3; a4; a5; a6; a7]) in VAA.
    (* [comment removed for export] *)
    eapply implAM_post_evt with
      (Q := fun _ bs ms' => vfprintf_stderr_post (Z_to_bv 64 0x5127c) (Z_to_bv 64 (bv_unsigned sp - 112)) gp tp (Z_to_bv 64 A) (Z_to_bv 64 RSTDERR) (Z_to_bv 64 (bv_unsigned sp - 48))
                               s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m1 (snd bs) ms' /\ snd bs = st).
    { apply implAM_fold. eapply implF_mono.
      - eapply (implF_tforall asegs (at_nodeA asegs) fstepS RNG (fun rr => match rr with Ok qq => snd (snd qq) = st | Unr => True end));
          [apply outsk_flush_leaves|].
        apply implAM_unfold.
        eapply VF with (A := A) (VA := (bv_unsigned sp - 48)%Z) (fmt := fmt) (slots := [a2; a3; a4; a5; a6; a7]) (args := args)
                       (r := r) (lo := lo) (canary := canary) (rstk := rstk) (rfmt := RFMT);
          clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, zlength; cbn [length].
        all: try reflexivity. all: try lia.
        all: try assumption.
        all: first [ exact VAA
                   | apply rodata_sh0_rclean; exact ROD1
                   | unfold inreg, RFMT; cbn; lia
                   | eapply rng_sub'; [exact RGstk | cbn; lia] ].
      - intros [|[[] [b st']]] RNG' ms'; cbn; intros [X EST]; [exact I | destruct X as [E P]; exact (conj E (conj P EST))]. }
    cbv beta. intros [] [buf st'] ms' [P EST]. cbn [snd] in P, EST. subst st'.
    unfold vfprintf_stderr_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & m3 & -> & MU3 & WM3 & MI3 & FRM' & FOK & ST3 & SF3 & SSP3).
    fix_ret.
    (* [comment removed for export] *)
    assert (FR3 : rw_cells asegs m3 (bv_unsigned sp - 112) [CB 32 j32; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
    { eapply rw_cells_transport; [exact FR1 | exact MU3 | exact WM3 | cbn; lia]. }
    eapply evtF_cut.
    { eapply (fprintf_i_post RNG); rewrite ?unsigned_lit by lia; [exact MI3 | exact FR3 | reflexivity | eapply rng_sub'; [exact RGstk | lia]]. }
    cbv beta. intros ms' ->. rewrite !unsigned_lit by lia.
    replace (bv_unsigned sp - 112 + 112)%Z with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
    (* [comment removed for export] *)
    release_frame FR3 ST3 (bv_unsigned sp).
    apply evtF_done. unfold afprintf_diag_post. cbn [fst snd].
    do 17 eexists. exists m3. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM3]|]. split; [exact MI3|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|]. split; [exact SF3|]. split; [exact SSP3| reflexivity].
  Qed.

  (* [comment removed for export] *)
  Definition adiag_args (RNG : footprint) (d : diag_msg) (m : amem) (fmtp argw : word) (lo sp : Z) : Prop :=
    match d with
    | DUsage s | DCannotOpen s | DReadError s =>
        fmtp = Z_to_bv 64 (match d with DUsage _ => FMT_USAGE | DCannotOpen _ => FMT_CANTOPEN | _ => FMT_READERR end)
        /\ exists (slack : list byte) (r : region),
             bytes_at asegs m (bv_unsigned argw) (zb s ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) s
             /\ ((- (bv_unsigned argw + zlength s + 1)) mod 8 <= zlength slack)
             /\ (zlength s < INT_MAX - 256)
             /\ (bv_unsigned argw + zlength s + 1 + zlength slack <= lo \/ sp <= bv_unsigned argw)
             /\ (bv_unsigned argw + zlength s + 1 <= 2^47)                  (* [comment removed for export] *)
             /\ (GLOBALS_TOP <= bv_unsigned argw)
             /\ rclean m r /\ inreg r (bv_unsigned argw) (zlength s + 1 + zlength slack)
             /\ rng RNG (bv_unsigned argw) (zlength s + 1 + zlength slack) /\ rrng RNG r
    | DTooBig => fmtp = Z_to_bv 64 FMT_TOOBIG /\ bv_unsigned argw mod 2^32 = 67108864
    | _ => False
    end.

  Definition afprintf_diag_stmt : Prop :=
    forall RNG (rstk : region) (d : diag_msg)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      a0 = Z_to_bv 64 RSTDERR -> adiag_args RNG d m a1 a2 lo (bv_unsigned sp) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      implAM RNG (s_diag d) st
             (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFPRINTF) fc None m (seg_rom asegs)).

  (* [comment removed for export] *)
  Lemma afprintf_s : forall (A n : Z) (fmt : list Z) (PIECES : list Z -> list (list Z)) (nf : Z),
    fprintf_i_pre_s_stmt A n ->
    0x10000 + 64 <= A -> A + zlength fmt + 64 <= 0x22740 -> zlength fmt = n + 1 -> 0 <= n ->
    ro_bytes_b asegs A (zb fmt) = true -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
    (forall sarg, zlength sarg < INT_MAX - 256 -> printf_pieces fmt [PA_s sarg] = Some (PIECES sarg, nf + zlength sarg)) ->
    (forall sarg, fp_calls (length fmt) fmt [PA_s sarg] = []) ->
    forall RNG (rstk : region) (sarg : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : St) (lo : Z) (canary : word),
      stderr_wfile m ->
      (exists (slack : list byte) (r : region),
             bytes_at asegs m (bv_unsigned a2) (zb sarg ++ Z_to_bv 8 0 :: slack)
             /\ Forall (fun c => 0 < c < 256) sarg
             /\ ((- (bv_unsigned a2 + zlength sarg + 1)) mod 8 <= zlength slack)
             /\ (zlength sarg < INT_MAX - 256)
             /\ (bv_unsigned a2 + zlength sarg + 1 + zlength slack <= lo \/ bv_unsigned sp <= bv_unsigned a2)
             /\ (bv_unsigned a2 + zlength sarg + 1 <= 2^47)                  (* [comment removed for export] *)
             /\ (GLOBALS_TOP <= bv_unsigned a2)
             /\ rclean m r /\ inreg r (bv_unsigned a2) (zlength sarg + 1 + zlength slack)
             /\ rng RNG (bv_unsigned a2) (zlength sarg + 1 + zlength slack) /\ rrng RNG r) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - AFPRINTF_DEPTH) -> (KHIGH <= lo) -> (bv_unsigned sp < 2^47) ->
      ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
      ashenv m -> rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> rodata_sh0 m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG -> rrng RNG rstk -> rrng RNG RFMT ->
      evtF asegs RNG (fun ms' => implAM RNG (stderr_fprintf (PIECES sarg)) st
                                        (afprintf_diag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F lo canary m st) ms')
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 RSTDERR) (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x511bc) fc None m (seg_rom asegs)).
  Proof.
    intros A n fmt PIECES nf PRE ALO AHI NLEN N0 ROB HFF P1 PP FPC.
    intros RNG rstk sarg. intros until canary.
    intros SF DA ST LO KH SPHI SSP MI FRM ENV RCS RSlo RShi ROD RGstk RGimg RG0 RRS RRF.
    unfold AFPRINTF_DEPTH in *. pose proof KH as KH'. unfold KHIGH in KH'.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof ENV as (Hgot & Hric & Hshb & Hini & Hlay & Hrmem & Hrpf & Hrwcs & Hrread & Hrfw & Hrsl & Hrmc & Hckp & Hisl).
    assert (AW1 : appW [(bv_unsigned sp - 2432, bv_unsigned sp)]) by solve_appW.
    pose proof (zb_length fmt) as LZF. unfold zlength in *.
    destruct DA as (slack & r & BY & HF & SLK & LEN & DJ & T47 & GA & RC & IR & RGs & RRr).
    pose proof (rclean_shclean _ _ RC) as (UNPr & HULr & WRr & APBr). unfold hull64 in HULr. unfold inreg in IR.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. rewrite length_app, zb_length in AB. cbn [length] in AB.
    pose proof (zlength_nonneg' slack) as SL0. unfold GLOBALS_TOP in GA. unfold zlength in *.
    (* [comment removed for export] *)
    assert (FZ : shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0)) by (apply (rodata_sh0_fmt _ A n ROD); lia).
    assert (RSHF : rng RNG (shad (A - 64)) (shad (A + n + 64) - shad (A - 64))).
    { unfold rrng, RFMT in RRF. cbn [r_rlo r_rhi] in RRF. eapply rng_sub'; [exact RRF|]. rewrite !shad_div. unfold ASHOFF. lia. }
    (* [comment removed for export] *)
    assert (BY0 : bytes_at asegs m (bv_unsigned a2) (zb sarg ++ [Z_to_bv 8 0])).
    { pose proof BY as BY'. rewrite <- (firstn_skipn (length (zb sarg) + 1) (zb sarg ++ Z_to_bv 8 0 :: slack)) in BY'.
      apply bytes_at_app in BY'. destruct BY' as [BY' _].
      rewrite firstn_app, firstn_all2, Nat.add_comm, Nat.add_sub in BY' by lia. cbn [firstn Nat.add] in BY'. exact BY'. }
    assert (NZ : Forall (fun b : byte => bv_unsigned b <> 0) (zb sarg)).
    { unfold zb. apply Forall_forall. intros b Hb. apply in_map_iff in Hb. destruct Hb as (c & <- & Hc).
      pose proof (proj1 (Forall_forall _ _) HF c Hc) as Hc'. cbv beta in Hc'.
      rewrite Z_to_bv_unsigned. unfold bv_wrap. rewrite Z.mod_small by (unfold bv_modulus; cbn; lia). lia. }
    (* [comment removed for export] *)
    eapply evtF_cut.
    { eapply (PRE RNG) with (lo := lo) (sstr := zb sarg) (RLO := r_rlo r) (RHI := r_rhi r);
        rewrite ?length_app, ?zb_length; cbn [length];
        first [ exact MI | exact ST | exact KH | exact FZ | exact BY0 | exact NZ | exact WRr | exact RGimg | exact RGstk | exact RSHF | exact RRr
              | reflexivity | idtac ].
      all: first [ assumption
                 | lia
                 | unfold INT_MAX in *; lia
                 | eapply app_blk_sub; [exact APBr | lia | lia | lia]
                 | eapply unpoisoned_sub; [exact UNPr | lia | lia]
                 | unfold KEND in *; lia
                 | eapply rng_sub'; [exact RGs | lia] ]. }
    cbv beta. intros ms1 MID.
    destruct MID as (u0 & u1 & u2 & x13 & x14 & x15 & x16 & x17 & u3 & u4 & u5 & u6 & m1 & j32 & -> & MU1 & WM1 & MI1 & ST1 & FR1 & INI1).
    apply evtF_done.
    (* [comment removed for export] *)
    pose proof (magree_of_munch asegs _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, (a < lo \/ bv_unsigned sp <= a \/ a < 0x67e000) -> outside [(bv_unsigned sp - 2432, bv_unsigned sp)] a) by (intros a Ha; cbn; lia).
    xport_env ENV MU1 WM1 as ENV1. xport_reg RCS MU1 WM1 as RCS1. xport_reg RC MU1 WM1 as RC1.
    pose proof (rodata_sh0_frame _ _ _ ROD MU1 WM1 AW1) as ROD1.
    eapply (afprintf_core RNG rstk) with (m := m) (m1 := m1) (A := A) (fmt := fmt) (args := [PA_s sarg]) (ps := PIECES sarg)
             (r := nf + Z.of_nat (length sarg)) (lo := lo) (canary := canary) (j32 := j32);
      first [ exact MU1 | exact WM1 | exact MI1 | exact ST1 | exact FR1 | reflexivity | exact FRM | exact ENV1 | exact RCS1 | exact ROD1 | exact HFF | exact P1
            | idtac ].
    all: try assumption.
    all: try (unfold zlength, AFPRINTF_DEPTH in *; lia).
    - destruct SF as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
      eapply rw_cells_magree; [exact AG1 | exact Hc | intros a Ha; apply OUT1; cbn in Ha; lia].
    - destruct SSP as [G1 G2]. split; (eapply rw_cells_magree; [exact AG1 | eassumption | intros a Ha; apply OUT1; unfold got_ssp, ssp_guard in Ha; cbn in Ha; lia]).
    - apply fmt_bytes_at; [exact MI1 | exact ROB | lia | unfold zlength; lia].
    - cbn [args_ok arg_ok]. split; [|exact I]. exists slack. unfold zlength. rewrite ?unsigned_lit by lia. unfold VF_FRAME.
      repeat match goal with |- _ /\ _ => split end;
        first [ assumption | lia
              | eapply bytes_at_magree; [exact AG1 | exact BY | intros a Ha; apply OUT1; rewrite length_app, zb_length in Ha; cbn [length] in Ha; lia]
              | exists r; split; [exact RC1|]; split; [unfold inreg; lia| exact RRr] ].
    - unfold zlength in PP. apply PP. lia.
    - apply FPC.
  Qed.

  Theorem afprintf_diag_proof : afprintf_diag_stmt.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_diag ()) [] "#0NGp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000g001WS10g003GS11g0050S12g005SS13g0061S14Q!s%1g006VS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%|g007;Q!tt$7gS1=!tk$!tc&>O1S1?Q1<O2Q12Q13Q!tg%@O1S1A!sc%8LS1B!sD'!u7$CO1S1DO1pB1000S1Ep,2Stg008nS1F!s\%9LS1Gf3O1g00;ES1HQ1<fLg00;_S1IQ1;g00<ES1J!vS2Q!to&=!s%-!sA5!s+%!u;&KO1S1LO1S1MO1S1NO1!s$?S1OO2S1PO3g00<cS1Q!vE$P!u,%=AS1RfZfXf6fMfLf4g00?AS1SQ1;fVO2S1TO7g00?kS1Ug00AKS1Vf7f5Q!sI%WO2S1WO4g00C3S1Xf6g00COS1Y!sG&XO2g00ClS1ZO2O2Q1Xg00EhS1[f7!sA$GLS1\!sS&Z!s8%hS1]Q!vH&!uj&^!s6$!v@+!x6$_O1S1`!sF%aO2S1b!se$HES1cf;f8!s4$J7S1dQ1Vf<O2S1eg00KYS1ff>!wp$M7S1g!s2&NeS1hf?fb!tt'PSS1ifcO1f>!s9$!ts&!t9$jg00R?S1kfdO1!t7$SkS1lfB!sq$UaS1mfgfAQ!u~+cO2fAO2O3Q1mfhQ!xv6!s%2!|:$nO1S1o!x;/p!s/'qO1S1r!soF!s%+!yv/!s/+!yc$sO1S1tO1S1uO1!s$ES1v!yd$WBS1wfi!ui$XkS1xfjfiO2Q1xfkg00ZWS1y!v:$\GS1z!|C'^2S1{flg00^RS1|!s=$fjO2S1}fGg00`7S1~fifhfgfffbfafXfWfVfUfTfSfRfQfPfOfJfFfEfHfGOES20g00b?S21g00c_S22!se+efdfc!sk$Bf_f^f]f\f[fZfY!s{8N!{j$KOOfJQ!}k'e?O2S23fIg00g5S24Q1<O1S25fHg00gWS26Q1VO1O7O7!#3#$!s+~!s+-i202a0pB0120Q1RfYfWf5fLfKf3!z1&UO2O7Q1UQ1Vf6f4Q1TO4Q1Xf5!zT$WQ!}H+Q1[f6O2Q!}>+YO2Q1!{n$cf:f7O2Q!|R%;O2Q1ff=O1Q1g!s,%hf>fa!sl&ifbO1f=!|;/`O2Q1kfcO1O2Q1lfAO1Q1mfff@!|%,bO2S27f@!|+'gQ1rQ1vO3Q1wfhO1Q1xfifh!yo%jQ!yj&iA!yP$Q1{fkQ!y]'iO2S28fFQ1~!xo+af`!xY8IfEfDfGfFOES29Q21Q22!yL4`Q1P!yMKfJOOS2:fI!yR%!}Q1!}02=!s>:6O1S2;!|s$2<!}:@2=O2S2>fHQ25fGQ!zD+g00k5Q1V!}9$l_S2?Q!}2&Q1{flQ1}fGQ20f0O7i213ms'!yZ$1Q!u0$!sw4g00mfS2@Q1@!#7%0!#3N14!ub7!#45:!#4>1!s%%!#88$2AO1S2B!s2%C!ux?!s$'S2D!s95Eg00nIS2FQ1@Q2EO2O3S2Gg00o<Q2@Q1?g00ohS2HQ2FQ1?Q1JQ!sm$2O3!sF$3!tv'>O1S2IO1S2JO1S2K!xD-!u?;LO1S2L!ty9MQ2FQ2KQ2M!ta%NO2S2O!s{$!xi$PQ!wP'!yZ3!w?A!s2'!ty%QO1S2R!tB'S!tY7O1S2TO2S2U!yX610FS2VQ1BQ1!wU$Wg010`S2XQ1AQ2GO2S2YO2Q1HQ!sA$1BQ1VQ2>O2Q2YO3dQ2Vg012DS2Zg012dS2[!sT&Zg013DQ2GO1Q2[!sQ%Q1Bg014DS2\g014dS2]Q1FO2S2^O1S2_Q2XQ2^g015PS2`Q!sD$Q2OQ2PO4O2S2a!t&&_g0160!t&&aO3dg016aQ1<g018IQ2?!~A&!#8i3Q1P!#8jNS2bfJf0fIQ25fH!vU,O2i221y!|\$2g019QQ1;Q2>g01:6Q2K!s4$NO3O3Q2Ug01:aQ2=Q2T!x}$N!v#$FQ2TO2O5O4g01<HS2cQ11Q1Rflf0fH!ts$F!#63%hO2!wp$<dS2dQ1VfmQ!~H1n!#5k'2O2fIQ1~fkfj!ut$dfc!u]8LfHfGfJfIOES2ef0O7!~y'!vW$j!vY3Q1Pf`!vYKOOfKQ2UfJQ25fI!vU,S2fO4i232DApB1123fig01>FS2gQ1FO!uu$mg01>fS2hf0O1fI!tC$G!v#&iO2S2i!v&$@OS2jQ!#HI$a!#=W&1@jS2kO2S2lO3g01BbS2mQ2gQ1DO1S2nQ2nQ2mQ10Q10Q2jg01C<S2oQ1VfLQ27g01D_S2pQ1Dg01E<S2q!#I\$1FeS2rQ1D!t7$CQ2HO2f1O3S2sO3O4!sq%GES2tQ1F!xI$jQ1\Q2Hf0O2Q1\f0!~;$oO1S2uO2O2i241c!w7$4S2vf!y>$jQ1Xg01GfS2wg01HFS2xg01HcS2yQ2y!tn%I@S2zQ1Ff3O2S2{O2!t#$5O1O2S2|O1!s5$7O1S2}O2Q2zQ1Df!sB$~O2!td'{Q1Yg01JfQ2uO2S30!sA$g01LMS31Q1X!t<$|Q2~O2fJ!#=x-lO2Q27O2!sr&XQ2|!#>z$!u3'LgS3!sI%!s9$hfLf!t++N[S33f0Q27Q!uG&{!u3,!t;$S34!v#&mfpQ27Q!s6$1xfpf0O2!s$7i251r!vf$5O2i265slack!s7$6O2S35Q!|?%o!|?2pg01PHS36!#F#%1R4S37f3O1O2fKQ1~fmfl!|R$ffe!{V8NfJfIfLfKOES38!|N4l!}7+!|R&Q1P!#?K$!|RGOOfMQ2UfLQ25fK!|N-39O4f0!{]&cQ2lO3Q!#OK$2l!s+$mQ!{L4Q!{G%P!x2&fO2S3:Q!{L$Q2qf7O1Q!{,+Q!{$%2vf7!zQ'Q2wQ2x!wy&3:!yj$Ff7O2S3;!z=03<O1Q!z5%!z',3;Q!yv&Q!yq+3<!yq%N!yq/pO2Q3:!yq-3<!yq-Q3!sD%!yl&P!yl&Q!yg$3:!tl';!yg4=!yg+tQ3:Q!s6$1xft!yg;!yb'!yY,>!yY&s!yY2tQ!yT&Q37f7!yO$OQ1~fqfpfofn!xl$!x[7RfNfMfPfOOES3?!yO4!sc%m!yW,Q1Pf1!#E|-!yW?OOfQQ2UfPQ25fO!yO/@O4!#Jj&72a1!tB$7!yF?O!w_&eO2S3A!yF,6!yF96!yF9A!yF&!vi$B!yF1C!yF7B!yF6C!yF%M!yF/oO2Q3A!yF/C!yF3A!yF+O!yF1A!tl'B!yF4D!yF+sQ3AQ!s6$1xfs!yFMEg01S^S3FQ2k!t,$8O1S3Gg01U^S3HQ37!#Co%2AO1S3IO1g01WMg01YLS3JQ1^Q1aO2S3K!#99$Q1^O2S3L!v'$H!sB$!s?'bO2!#P4-S3M!sK'!sY$Ng01Z4S3Og01ZPS3P!t&%f1O3pB0!xy$82Ha!u1$8S3QQ3NQ3O!si'!t'/!sF$Rg01[4S3Sg01[TS3TO1Q2gQ3T!u8$\@S3UQ1F!s3%^S3V!s3']<S3Wg01]`S3X!s;'^KS3YQ1{Q1{g01^jS3Zg01_JS3[Q1Fg01`5S3\!s1&XS3]Q1FQ1rO2S3^Q!s4&J!#Y/$3_O2S3`O3S3ag01a;S3b!sI-!#I61!#N]62J!#G\8O1O1S3cO2S3dO4g01abS3eO7g01bBQ!uC&Q3ZO2S3fg01bdf0f2Q2V!#F{$cVS3gO2S3h!#G6'd6f0f2O2Q3g!#F3$db!|N$Hf1O3O4S3ii294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!|1&1rQ!u}%jQ3cO2f0i2<7__arith!sO$<i2=7__sat12!s7$=i2>!s7&3!s7$>!|E$jQ2kO2e!#Ex&zQ1FQ3HO2S3k!#HI$!vt&=!#?L$3lO1S3mQ3kO3g01eAS3n!sY$m!sO$X!#>$&k!}7$3_!~_&!#P7:!#Lc-4Q3l!w]=O1S3oO2i2?1z!{#$?Q3KQ3MQ3QQ3RQ3SQ!z^/Q!zY&Q!zT&Q3W!x,,!zE&Q3ZQ!z;$Q!z6$!s+'d!ya&3mO2O3Q3`O3Q!yv+3oO2S3pO4Q3eO7Q3fQ3i!x#%!ws%!wj02yQ3c!sn$!v#%3oO2f0!wd%!wY%!wN,!vU'!sU2eQ3kf0O6i2@1H!sT$@!wp'yQ3G!#4|+O2!v,n!#NC$!xs$q!ur-GO2!uoGH!sP$S3r!ub83reQ3hg01e]S3sQ3HQ!|<-gYS3!#Gx%g01h5g01hS!#G|%g01i0f0Q!#Gv$!#Gq%3uQ3HO3!|l%O2Q3hQ!#Jx'\!#:$%!zG$0O2S3vg01iMf1f0!sg$000i2A4sarg!su$A!sb+2VQ2gQ2\!s%,!tb$O2S3w!s-$!s',S3xO1!w6$x!#;'$!#P2$AS3zfrfqf5!#=u2fg!#=pH!#\m2f0fGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7Ox!tK$3fdf0O6!s2$@!ue%n201100001012!s/$00!#@v%n!#@v1o!#Pj&Q2hf2O1O2fJQ1~!u8+efd!t~8MfIfHfKfJOES3{!#@v3!#GE1fcQ1P!uzMOOfLQ2UfKQ25fJ!#@v-|O4e!ul%i2B5argv!#df$Bf0!{g%!#Pv-kHS3}!#Pv/2iO7Q2!#Pg4m1S3~O2S40O3Q!#Ju<Q!#Jp+nlS41!#Jp'!#JA/!#I<1!sz$!#I<$40Q1<Q!#EJE41!#EJ'!#Ds/!#Cn+!#Ch%3EQ3FQ3~Q1JQ2QO1S42g020\S43Q41!#?q&;O1O1g022Q!#3>maQ!#<w8=!#8@0!s+1!#aE$!#83'44!#8F345O2S46!#4&E3jQ45!#6c<3jQ3~!#;3243O2S47!#;3-2JO1S48Q47O3Q!#:~$48Q!#:~-3~!#:~+3o!#4=%!#:0y46!vr&48!#:00!#9}L45!sc$!#9}J3~!sU2eQ47!#3X$!#9x042!#9xy!#9m,42!#9mJ42O2S49!uR849eQ3hQ3sQ43!#9h'Q!#9c$3uQ43!#9;83vg024S!#9%-!#8y%!#8,~!#8,~!#8,,3}!#8,'!#7V/!#6Q/C4path!s4$C!#6P526TS4:!#6PF28=S4;O2S4<!#6PI2:7S4=!#6PH<!#6P+<!#6PJ=!#6PO4!#kv'_O1S4>O1S4?g02;fS4@Q4=Q42g02=Z!#6N|!#q,4=Q!#6,6AO2S4B!#6,IA!#6,?4;!#6,3@O2S4C!#J:/`O1S4DQ4C!#6,+D!#6,/4;!#6,~!#6,1B!#3?&D!#6,[A!sc$!#6,J4;!sU2eQ4C!#6,7?!#6,~!#6,%?!#6,K?O2S4E!#6,8E!#6,'@!#6,6@!#6,=?[!#6,~!#6,~!#6,@4:!#6,C!#5},1Rfkg02A[S4FfG!uO$E!#]`%gO2S4GO7g02CDS4H!tH&l!tH2m!tH,FO2fHQ1~!vR+cfb!v@8K!v4$IfHOES4I!#HR1bfJQ2U!#u13S4JO4!ww&123!u0'CcS4K!u0+4G!#7{-_!#7{'ELS4LO2S4MO3!~p&2w!u^&^O2Q1]Q!$7E%9O1S4NO2S4O!#Uk;!s%/q!#5/2!#53$PO1S4QO3Q!#uo:!#95+GES4RO2S4SfIQ!#uI0f!#94,aQ!u3%!#94$MQ1<!u?,27Q!t}$!t@-q!t@2rQ4SfMQ1~!{A+hfg!{/8P!zy$NfMOE!#M43!{{3f!#g+$!|$JOOfOQ2UfNQ25fM!#zT,!#:g0!wf,j!uM,fCQ!$2C$JO2g02I1Q1;fm!#e-'2H!x<&mO2S4T!#bj$4Tg02IdQ1;!#4y$f@Q1gfNO1Q2jg02JMS4U!#gy%!$/M1!#J/4!s%2MO1S4VO1S4WO1S4X!xt7!xz'YQ2rg02L1S4Zg02MTS4[!$0m94!tC4!s/2=Q4>!t-3\!s,%]!tJ42O1Q2rQ4ZQ!t?<=!u_==Q!$BuB!t/\!t8-!$,{$S4^!t7?S4_!t:G!w|/!x01!t,3S4`O1S4aO1S4b!s?-!t3C!ss%a!ss0!sZE!t1/S4c!sX$3SQ4ZO1O3!s$,S4d!#n{$!zT8!vp2!s5-!z<%S4e!te0!t@-f!tn7!vE44`!sZ/gO!uR'!tx+S4h!tn14_!vKC!s%D=!s%?!$6:8S4i!s=7!sI1j!u13k!vy7!u\%S4l!u>%g02O7!$&%%!#A8+1S4m!u^'m!w~/S4n!v-2c!w/:!s%|!v%Go!sIC!{$72H!up%p!s?'p!zp1S4q!zj>!#3V7!sD-4V!tH%S4r!tc;S4s!}@E1!#3^:!sA+sO1S4tO1S4u!s|%vO1S4w!tD;!~'A=!tE:!uJ%!t$$x!t$@!yS0y!v_A=!s54!xc+W!s{'S4zO1S4{!s4'|!t@/S4}!uA@!s%5!s>/4Q4!$M^B!vJC!sx4!s>34Q!wa%~!u#&50!t:=S51!v_252!z@G!uD+z!sr'S53!t%/S54!x`O!sv+!yZA!#4$+55O4S56!xYA!ta37!taW!s20t!tm<!s$'!tu28!#9rB!yt259!#<}B!xY1!s+%!xQ?!t^1:!|,G!s/$!{f'!s$/S5;!{cI!vs1!}vKS5<!tm%!xGC!tp&!#Bz3S5=!#<&G4P!tUA>O4!#>mA!vD+\!tL/?!s3/@!#>^?!sy8!s>~!s>=n!v&2!s$y!w$2AO4!$018O2!#N%%t!#N%1uQ4SfPQ1~fr!$64%kfj!#M67SfOfNfQfP!#N%5q!$612Q1PQ4M!$U00!#N0<OOfRQ2UfQQ25fP!#N&-f0!yH&QQ4YQ!#EJ0RQ4fQ!#Cm0RQ4_Q!#Au0RQ4lQ!#A30RQ4cQ!#>R0RQ4sQ!#;+0RQ4}Q!#7^0RQ54Q!#5z$B!s<07Q!#4A0RQ59Q!~t1RQ5;Q!}@+!se1=Q!|&-RQ5@Q!x8A!sa'S!ux5S!ux5S!ux5S!ux5S!ux5S!ux5S!ux,C!s<0!ux3S!ux5S!ux0!se1!ux0S!uxA!{0&x!{02yQ4SfTQ1~fvfuftfs!zP$!z>7WfSfRfUfT!{06!s`%r!{8,!{0&j!$ch5!{86OOfVQ2UfUQ25fT!{08U!w{5V!w{5V!w{5V!w{5V!w{5V!w{5V!w{,D!s<0!w{3V!w{5V!w{0!se1!w{0V!w{C!s_'W!uc5W!uc5W!uc5W!uc5W!uc5W!uc,E!s<0!uc3W!uc5W!uc0!se1!uc0W!uc?!z^&|!z^2}Q4SfXQ1~fzfyfxfw!y~$!yl7[fWfVfYfX!z^6!s`%v!zf,!z^&!#^'3!zf9OOfZQ2UfYQ25fX!z^8Y!wf5Z!wf5Z!wf5Z!wf5Z!wf5Z!wf,F!s<0!wf3Z!wf5Z!wf0!se1!wf0Z!wfA!s]'[!uN5[!uN5[!uN5[!uN5[!uN,G!s<0!uN3[!uN5[!uN0!se1!uN0[!uN=!z4%p+01A!z71p+01BQ4Sf\Q1~f~f}f|f{!yZ$!yH7_f[fZf]f\!z:6!s`%z!zB,!z:&r!#>>4!zB7OOf^Q2Uf]Q25f\!z:8]!wW5^!wW5^!wW5^!wW5^!wW,H!s<0!wW3^!wW5^!wW0!se1!wW0^!wW?!s['_!u95_!u95_!u95_!u9,I!s<0!u93_!u95_!u90!se1!u90_!u9;!yh,E!yh5FQ4Sf`Q1~p+01C!yz$!z:$p+01@!y<$!y&7cf_f^faf`!yt5!si3~!z,,!y}&v!#=34!z,7OOfbQ2UfaQ25f`!y}8a!wW5b!wW5b!wW5b!wW,J!s<0!wW3b!wW5b!wW0!se1!wW0b!wW=!sY'c!t|5c!t|5c!t|,K!s<0!t|3c!t|5c!t|0!se1!t|0c!t|9!yS,I!yS5JQ4Sfd!yS&G!ye$!y}$p+01D!xm'!x[7!#wL$efd!yV9!sl2C!yj6!yb&z!#<74!yj7OOffQ2UfeQ25fd!yb8e!wQ5f!wQ5f!wQ,L!s<0!wQ3f!wQ5f!wQ0!se1!wQ0f!wQ;!sW'g!tg5g!tg,M!s<0!tg3g!tg5g!tg0!se1!tg0g!tg7!y8,M!y85NQ4Sfh!y8&K!yJ$p+01Ip+01H!xO,!x48k!~j$ifh!y;9!so2!z=7!yO%!yA&~!#;>4!yI7OOfjQ2UfiQ25fh!yA8i!wE5j!wE,N!s<0!wE3j!wE5j!wE0!se1!wE0j!wE9!sU'k!tR,O!s<0!tR3k!tR5k!tR0!se1!tR0k!tR5!xo,Q!xo5RQ4Sfl!xo&Op+01Np+01Mp+01L!x',!wb8!#Wj$mfl!xo9!so2!yt7!y'%!xo%p!#3P9!y'?OOfnQ2UfmQ25fl!x{8m!w<'!vR,n!w95n!w95n!w9/!s9+!sr6!wF0n!wF7!sS'o!tG5o!tG5o!tG5o!tG5o!tG2o!tG3!xe,U!xe5VQ4Sfp!xe&Sp+01Rp+01Qp+01Pp!wy0!wU=!#UP$qfp!xn9!sx2!ys7!y&%!xn,!#3'<p!y&DOOfrQ2UfqQ25fp!xz8q!wF5r!wF5r!wF5r!wF5r!wF2r!wF5!sQ's!t25s!t25s!t25s!t22s!t21!xP,Y!xP5ZQ4Sft!xP&Wp+0!xz&p+01Tp!w[0!w7I!#SN$uft!x\9!t+2!yj7!xp%!x\,!~p=p!xpPOOfvQ2UfuQ25ft!xh8u!wI5v!wI5v!wI5v!wI2v!wI3!sO'w!su5w!su5w!su2w!su/!x>,]!x>5^Q4Sfx!x>&[p+01Zp+01Yp+01Xp!w=0!vqQ!#Q[%yfx!xG9!t52!ya7!x[%!xG,!~I=p!x[\OOfzQ2UfyQ25fx!xS8y!wI5z!wI5z!wI2z!wI1!sM'{!s`5{!s`2{!s`,!x%,a!x%5bQ4Sf|!x%&_p+01^p+01]p+01\p!vw0!vSU!#Ok$}f|!x+9!t82!yO7!x@%!x+,!}q=p!x@hOOf~Q2Uf}Q25f|!x88}!wC5~!wC2~!wC/!sK&!t,$!sN1!s9&!sQ%!wl,e!wl5fQ4!up$A!wo&cp+01bp+01ap+01`p!vb0!v>U!#N/&p!v++!wx9!tA2!yF7!x4%!wx,!}J=p!x4hO!s_$CQ2!t,$BQ25p!#^>$!x%5!sG%!wI4C!wI'g02PZS5P!%LT'p+01dO2S5Q!#{38!%Id2S5RO2S5SQ5QQ3SQ3wO1S5Tg02RKS5U!sz,ZO2S5V!$Cr$!$CR$5V!s1+4OO2S5W!s4&!$I+&p+01\O2S5X!sG$!%#W0!$Qi0JQ1^Q4NO2S5YQ!%$>'!s7%Z!%$A%!t3%[!%$D/5\!%#_%!%$/$4N!%$/+!xv$8S5]!sH&5W!%#y/5^!tD&3_O2S5_!tD,!$y`$!%%\$]!sH,`!%%g15a!tI03_!tI5b!%%L/!sh0!sF$cp-0Q!%=K%rQ3Tg02S<S5dg02ShS5eQ1Fg02TQS5f!s1%U:S5gQ5gg02UYS5h!x/%iO2S5jQ!sV$Q!sQ$Q5gQ!sD$2S5k!s9'hO2S5lO3O3g02V8S5mO2!$V'&O3S5n!%&p+2VdS5oQ1F!$V;&f1g02WBS5pQ1Ff2O2S5qO4S5r!$VT&g02W`S5s!$VY8!$xqD!zj8!s%?=!s%RpO1!s$aS5tO2S5uQ3bg02XDS5v!u/$!%P`%2S5w!$X{%S5xQ24Q1{O1Q!v0W5w!t2&gS5y!s7$!t8%5O2S5z!vO=!$'\&!$KD$S5!$1%1S5|O2S5}O3S5~!ty'60!ty'g02YJS61!tg7g02YnS62!sB7f4O6S63!uIBuQ3bQ!uD&!u9'5RO2S64O3S65!t^&O7O8O8!$\\:i2D4__x!%97$Di2E4__x!$Vj$Ei2F4__p!sB%FS66!|j,1XQ5tf1O2S67Q1Xf2Q1Yf1Q!v,$68O2S69Q31f4!sO%Q1Yf2!tj&:!#4d2!}p$D!s+$E!s+$FS6;f0Q!%8i&p+01lO2S6<Q4jO!#ZV$Q6<fn!#8F$5!$^^4i2G!%/q%4!s7$Gi2H!s7&!sT%Hi2I!s7&!$a<$Ii2J!s7&7!s7$Ji2K!s7&8!s7$K!%:^%5Q!tT$!uN&5SO2O2e!sB+g02ZRS6!%_,&[!sG'g02\5S6>O5g02]eQ2rQ3wQ2`!vl&5SQ5QO4Q5TO3!yL$_Qp+01EQ4LQ4NfrQ!#9+-[O2S6?!#7a$6@!#5_%6?O2Q!#8|7]O2S6A!#8|5S6B!#9#/5YQ5\Q5]Q5^Q5_Q5aQ5bQ5cQ!$ykr=!|d'!#3Q,!$G66S6CO2S6D!$jHH6C!$g-+S6E!x}/!xr%!xg%!x\%!xQ%!xF&!$ji%LO2S6FeQ6@Q!v7~!v7,!$g;-NO2S6G!u_C5Z!$g36!uTB5Z!uI~!uI2!$lU,6DQ6G!$lM%S6H!$lPQ6C!v2$!#>d$6I!$lS;!urB!$lq+L!sv/J!$lt$O7g02aK!|w$g02c6S6KQ1YQ4L!sN&LO1S6MQ6KQ6JO1S6NQ1FQ2H!#?v$O4g02d\p+01jQ6KQ1rO1S6OQ1YQ6KQ3oO1S6PQ6OO2Q6M!s<$NQ6MO2S6QfnQ1Q!sr$yg02fBS6Rg02gjS6SQ1rQ2}O2S6TO2S6U!sL$jQ1Xf0!sd$!uI&6MQ6QO2Q2yf0!t&$P!%FN+pB012?!t0+Q6RQ6SQ6L!s~$O2S6V!s{+Q6Uf0!s{'!sp&N!sp%!s`$U!t&%Q6U!s`%W!t->J!t-+X!t-/Q6VO2S6Y!u/'VQ1Yf0!s<$O2Q!sx?3o!v$&ZO2S6[!s{&!sp1Q6X!sq&S6\!u%+f0!u$&!t'-5UQ!#GY%!#5y%5X!#6/:^O2!#6+5g02hGS6]!tD$C!y8&^!%L^$!#7%%^!s1+!u/%_!s?'SQ!sP&S6`!#I$=!}K/6]!uw'!sk&3oO2Q!sy,Z!sn2!}{/6]Q6I!th0I!sb0S!sE'S6a!sm26]!z@'!sS&1r!sa0T!v34i8S6b!s['g02iYS6c!$iA&}Q2HO3S6dO1S6e!$z1&r!{_%j2S6fQ2}!s|$!wH$!{b'gO2O3!t0+jOS6h!te,\!w#,iQ!$i{'6g!sB%6g!sB&j!tx'g02k6S6k!sh0!tg$2S6l!sh$!s7$!sh%X!sh$H!xl,g02k]S6m!se+6d!u>&6T!uT$!sM+lCS6n!sM6gQ1r!sM'Q2cg02liS6o!ue,peQ6pQ6b!y<'Q!vI+6^!{;$!vD%`!vD%!ya+q!vD,Q6h!sc,!v4/qO2S6r!v7$q!sE$!uM'Q6k!sX,!u|/q!u|&q!u|0Q6m!sU,!uP+`!uw-Q6n!sH6qQ6^!ur-Q6o!u6,seQ6s!um$I!um3I!um-a!um&!zq't!um2I!um6t!x{&t!sZ&u!um0I!um6t!um&t!um5I!uK3a!um3!sH4tQ6I!um3!u6'veQ6vQ6b!~>+!um+3o!um-Z!um%!#5\'w!um1!sc+!um/wO2S6x!up$w!x\4!sX+!um/w!um&w!um4!sU+!uK+Z!um2!sH5wQ3o!um2!u6+yeQ6yQ6b!#6f'2?O2S6z!#7:$!#39'4O!#39%{O1S6|!#39&!sZ'@O2S6}!vE&4OQ6SQ6}!#7T%!y<$!s3'!y90!s;%Q5[!vJ,!#8?,2AO2S6~!#Gw$7!%lO$Q70!#8R/!yN$!sI%Q1\!tt&2S71!vj&4O!sx0BO2S7!#9<$S73!w&%73!w&4!sI&Q6{!v`'S!sj,CO2S74!sG%!w?1!s<'!s]+!tI/DO2S75!sG%75!wT2!s?&S76eQ76p-0!s%+Q!#O=%!s%4!#Y;&nSS77!#X^3gQ5iO1S78O1S79O2S7:!sD&78O2S7;O3Q5dQ!#Ym&o?S7<!s1&h!t+$}O2S7=Q5lO3!t'&7;!sU'30QS7>!s1%1:!s-&[!#Uq&7?Q5jO3Q!sw$Q7=Q5k!$sW&Q5m!y#%rQ3TQ!u,9!s%$79O1O1S7@O1S7AO1S7BO2!u7'AO2S7CO3!sg,7CQ!t^$Q7?!sK'@O2!t@%!u[&Q5k!s/'l!tn$!t\+!#[_-O3!#H0'!#[Y$!s+/!#[e&4Q!#[`$5O2O4f2!sD28!sD&7O2O4O4f1!sj8!sL'6!sj$3!sD:8!sj%O4!#I^'!#YY9!#\zWqg0329S7D!%Vx&!xb$E!#X|&7F!#X|+32`S7G!ss8!#Xw9:O6!#XtAv!tB$!}H$HQ7DQ!tH+O7O8!#\BB!s=9g033DS7I!v'U7Eg033hS7JQ3q!tV'6S7K!tW+!vjApQ7J!#Mx$g034OS7L!s|%!#]e&6O2S7MO3Q7HO3!t-'!u\ZQ!w`,Q!w[:!#R@E!tg%3IO2S7N!#Og&!x;:;O6!t}_!vcJ6H!vc+Q!v^,wO3Q7N!vS~!vS+!us:<!{0I1LO2S7O!{0j!vSL!#bE$6D!%BN$!v^6!tk%4!#7D'PO3Q7O!zC~!zCU1sO2S7Q!zCB=!zC~!zC,3^!vc7zO3Q7Q!vS7!urX!#Z-$!#\Q$jO2S7R!t1$S7SQ3b!tK'RQ7PO3S7T!#Z<'!szE7T!y#&!sj+!|N%TO3!%H\%!s>%S!sM3!#4J$SO3!uZ,7O8!s$1!#[e:!#hp$!#hh&L4__x!%Bp$Li2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x!%DN$Oi2P4__x!#zo$Pi2Q4__x8!s4$Q!#i\$i2R4__p!#V6$Ri2S4__p!t6%Si2T4__p!t6%T!#AuG6iQ2jf9Q1\f8!#Ha1dg0352S7U!s7%S7V!#I~4f5O2f9!#FM-!#If+f9O2f<!sv+!se+!#MT,f6O2f:!se3f?Q1\f:!t]1!se,!#Q&+f7O2f;!tL:;O2fB!se51r!se,8!to%!#E[+!sb%yQ4jf8O2S7W!s3&9O2S7X!#Vs%yQ7XQ1Y!sA&:O2Q7X!#CU$yQ7W!s@,;O2Q7WO!#[-'1!#mh-!s+G!#n40L!s+$M!s+$N!s+$O!s+$P!s+$Q!#nX$!s+$R!s+$S!s+$Tf0Q6jQ6rQ6uQ6xQ6wQ6tQ6qQ6gQ6ZQ6aQ6`Q6Tf;f<fAfBfGfHfMfNOD!#cS$!v1/Q6TO2S7!uU&Q6`O2S7Z!v3,Z!uq+!#Rs$7Z!v4+Y!sA-ZO2Q7Y!v5'ei2U3H2!#o&$Ui2V3H2!#oH$Vi2W3H2!#of$Wi2X3H2!#p+$Xi2Y3H2!#pJ$Yi2Z3H2!%yJ$Zi2[3H2!%yh$[i2\3H21!s3$\i2]3H2!#ez$]i2^3H1!}t%^i2_3H!#pT%_i2`3H!#pr%`i2a3H!#q8%ai2b3H!#qV%bi2c3H!#qt%ci2d3H!%zt%di2e3H!%{:%ei2f3H1!tP%fi2g3H1!tP%gi2h2H!tO%hi2i2H!tN%ii2j2H!tM%ji2k2H!tL%ki2l2H!tK%li2m2H!tJ%mi2n2H!tI%ni2o2H!tH%oi2p2H!tG%pi2q2H!tF%q!s+$@!s+$!#hrGi2r!#sm%!t{%ri2s!s7%!vj&si2t!s7&!t=%ti2u!s7&!tZ%u!#dF+!#d3,Q6[!#d4,eQ6Pg035OS7[Q3oO1O6Q6NQ7[Q6J!s3%M!s3$L!s3%OQ7[Q1rO1O6O7Q1m!#i\%MQ6QO3g0376!$/Z%kg038\S7\p+01hp+01gp+01fp+01ep!$2C'!$1}+!$7MFp!$2CM!$2/+Ep+01GOL!$5L4l!$5L%G!$5L%ip!t{5!$4@+!tWUJp!$3Q/!$3e$!$5O8!vA7dp!$705!vP}!$5m2!$5O$I!$5O%H!$5O%!&Oy/3:!sB$kp!u8~!u8^p!$8#4Efzp!$;\$UQ!#{C%!#^c&A!#lf:_!#lf7!#v5G!#>&$!#v;2!#T?%qf!#vF'!#ShD!#HS@z!$'x+7PQ5}!#A|'!#I;I!sf164!#E@-!#BTE!#@e&Xf0Q68!vq$f1Q6:!vP-!#<B'f0!vx,o!$'<$!$R]$O!#6L$!#wnMf}fdf\fXf4fLQ2V!%Zf$O2S7]f1frfsf0ObQ2?Q!#44$!~<=!zP,!$D`Kp!~`N!zA$!~e$Hf0OMS7^Q2m!&tH%!s/~!s//EQ1E!&CJ,jQ1HQ2?f!&XL%!%FKB!s;'!&[{:O2S7!%aQ%!$@i-27O2S7`!$5T/3I!$'L'7aO2S7b!xq$26p+025!%fF$Q4MQ1P!w[%!s|,!so%4~O1S7cO2O2S7d!%fp&f6Q7dp!#4%Dp!$E&'f5f4f3f2!#5;$YQ51p+01XQ25f1!$Ca,3Q2jg03<US7!$0j3!tb%5RO2Q7`!$0r%p+01Wf1!s^'>7S7f!#;X%!s='!&jT%!vS$g!s6$U!s6$p+01UQ7b!$In-1Q7b!%?1$g03?YS7h!#c+/!s%_7B!x::!s$<S7if0O2S7j!%@l'p+01g!%K{,p+020!s621!s628!s611m!s62l!s62k!s62j!s62i!s62hO!%[R7!s$-!$M\&1!$~G&S7k!#AF&O2O2i2v3j3!#OO$vO2i2w2m!&j-$wO2i2x2t!#PC$xO2i2y2t!#P_$yO2i2z2t!#Ok$zO2i2{2t!#P/${O2i2|3x1!#>6$|O2i2}3x1!sn%}O2i2~3x1!so%~O2i303x1!sp$30O2i313x1!sq$31O2i322t!tm$32O2i332t1!s4$3O2i342t0!s4$!$OX,n!#A24o!#A2%J!#A2%lp!#=_&jp!#6'&!|W,!#5_TMp!#<k/!#?9%!#A2,f2!%kR$!#5Z~!#5ZFA!#5Z%!#4p79O2S7lQ!#4Y$m!#4Y$8p+027!#4Y?lQ!#4Q&n!#4Q-np!#A^N!#4Q0[!#4Q%Z!#4Q6Q!#4L8l!#4L%l!#4L,Y!#45&!#4G'!s8,!#4=2WQ7m!#4=1!%`G&!~c2!};222!s623!s62:!}k2o!s62n!#3'e!~cC!~S1!~L'!~F'!~@'!~:'!~4'!~-'!~#'!}x'!}q'!}j'!}c'!}]'!}W'!{T~!{TGB!{T?:O2S7o!{T&p!{T%9!{Y$f>!{T>o!{T+q!{T/qp!#BS9!{Y8!{T1\!{T&[!{TNo!{T&o!{T-Z!{T4Z!{T<XQ7p!{T2p!{T9j!{DB4!s62;!s620!{dv!{T~!{T\!#9w'22!#9w323!#9w%N!#9w$20!v$$!uu$!uj$p!yT0!$a@<p!#:39Qp!#Ox/!#P4$!#9w/6!#9w~!#9w+!}@:D!}@?<O2S7r!}@&s!}@%!}Y%f@!}@>r!}@+t!}@/tp!#=r4!}J=!}@1^!}@&]!}@Nr!}@&r!}@-\!}@4\!}@<ZQ7s!}@2s!}@9!{p225!s626!s62=!s62!#:F21!}`f!}@~!}@V!{C~!{C>E!{C?=O2S7u!{C&v!{C%<!{H$fAf=!{C<u!{C+w!{C/wp!#F<9!{H8!{C1_!{C&^!{CNu!{C&u!{C-]!{C4]!{C<[Q7v!{C2v!{C9m!{3B7!s62>!s623!{Sv!{C~!{CT!#9U+6!#9U47!#9U%R!#9U%4!v0$!u}$!ur$p!#9Z&!yQ$!#V#<p!#9i9Up!#[4/!t:%!#9U/:!#9U~!}/;G!}/66z!|z&x!|z%>p+02=fCf?!|z;6z!|z+y!|z/yp!#=5/!}+B!|z1a!|z&`!|zM6z!|z%6z!|z-_!|z4_!|z<]Q7x!|z2x!|z9!{R2!#WL229!s62@!s62!#9o24!}Bf!|z~!|zN!z}~!z}5H!z}7}!z}&z!z}%?!{&$fDf@f<!z}:}!z}+{!z}/!#XG$!{&K!z}1b!z}&a!z}N}!z}&}!z}-`!z}4`!z}<^Q7z!z}2z!z}8!#_[3!zm3!#Sv12A!s626!{5v!z}~!z}L!#8q+:!#8q4;!#8q%V!#8q%!#Zw$p!#h\'p!#8v%!#Ka$!#ZQFp!#9,/Yp!#^Z/!#Ka$!#8q/>!#8qv!|i:J!|i672!|i&|!|i%Ap+02@fFfBf>!#Bd92!|i+}!|i/}!vK1!|sB!|i1d!|i&c!#BdM!$xC$Q72!|i-b!|i4b!|i<`Q7|!|i2|!|i9!{A3!#T{2<!s62C!s62!#9@27!}1f!|i~!|iF!zl~!zl+K!zl74!zl&~!zl%B!zq$fGfCf?!zl:4!zl'80f;!zl+80p!#D6-!zqC!zl1e!zl&d!zlN4!zl&4!zl-c!zl4c!zl<aQ7~!zl2~!zl93!z\B!#R_2D!s629!z|v!zl~!zlD!#8O+>!#8O4?!#8O%Z!#8O%!#Q;$p+02:p!#d%&5p!#J[%!#Y7Lp!#8c&]p!#]2/[!t:$!#8O/B!#8Om!|X:M!#T9>EO2S81!|e%82!|e%Dp+02CfIfEfA!|e981!|e+3f=!|e,3p!#N#8!|o9!|e1g!|e&f!|eM81!|e%81!|e-e!|e4e!|e<cQ8!%co/1Q82!|e9!{=3!#Sq2?!s62F!s62!#9'2:!},f!|e~!|e>!zh~N!zh?FO2S8!#8O%85!zh%Ep+02DfJfFfB!zh:!#8O+6f>f:!zh'!#Cg+!zmG!zh1h!zh&g!zhN!#8O%8!#8O-f!zh4f!zh<dQ85!zh25!zh96!zXB!#Qo2G!s62<!zxv!zh~!zh<!#8G+B!#8G4C!#8G%^!#8G%@p!#Pf'p+02=p!#uO'p!#P@Np!#8[&ap!#[|/!#J1$!#8G/F!#8Gd!|T:P!|T?HO2S87!|T&8!|T%Gp+02FfLfHfD!|T:7!|T+9f@f<!|T'!vA$!#MG1!|^=!|T1j!|T&i!|TN7!|T&7!|T-h!|T4h!|T<fQ88!|T28!|T9!{+3!#S62B!s62I!s62!#8n2=!|tf!|T~!|T6!zWuQ!zW?IO2S8:!zW&;!zW%Hp+02GfMfIfE!zW::!zW+<fAf=f9!zW%<p!#T}9!z\8!zW1k!zW&j!zWN:!zW&:!zW-i!zW4i!zW<gQ8;!zW2;!zW99!zGB!#Q42J!s62?!zgv!zW~!zW4!#7}+F!#7}4G!#7}%b!#7}%!#FH$p!#P9'p!#8&&!y6$!#EzFp!#89/!$Vw,p!#I_'!#7}/J!#7}[!|C:S!|C?KO2S8=!|C&>!|C%Jp+02IfOfKfG!|C:=!|C+?!#ls$!|C%?p!#Lg/!|MB!|C1m!|C&l!|CN=!|C&=!|C-k!|C4k!|C<iQ8>!|C2>!|C9!zs3!#RS2E!s62L!s62!#8L2@!|cf!|C~!|C-!zFlT!zF?LO2S8@!zF&A!zF%Kp+02JfPfLfH!zF:@!zF+B!#l<$f8f6Q8!}b$!#T41!zK=!zF1n!zF&m!zFN@!zF&@!zF-l!zF4l!zF<jQ8A!zF2A!zF9<!z6B!#PD2M!s62B!zVv!zF~!zF+!#7[+J!#7[4K!#7[%f!#7[%!#>4$!v,$p!#OJ&!#hf$p!#EDNp!#7o&!$KP1!#Hs$!#7[/N!#7[R!|2:V!|2?NO2S8C!|2&D!|2%Mp+02LfRfNfJ!|2:C!|2+E!#k]$f:f6Q8!v4$!#:i+!|<B!|2020!|2&o!|2NC!|2&C!|2-n!|24n!|2<lQ8D!|22D!|29!zb3!#QV2H!s62O!s62!#8&2C!|Rf!|2~{!#7JM!z5:W!z5?OO2S8F!z5&G!z5%Np+02MfSfOfK!z5:F!z5+H!#j~$f;f7Q8!}R$!#S%+!z:B!z511!z5%20!z5N!%mM$Q8F!z5-o!z54o!z5<mQ8G!z52G!z59?!y}B!#OG2P!s62E!zEv!z5~{!#79+N!#794O!#79%j!#79%Lp!#=g'!v&$p!#_b'p!#=ANp!#7M%!$Hj2!#H/$!#79/R!#79I!{y:Y!{y?QO2S8I!{y&J!{y%Pp+02OfUfQfM!{y:I!{y+K!#j:$f=f9Q8!v5$!#\-6!|'8!{y13!{y&2!{yNI!{y&I!{y,21!{y3!s8-!{y3oQ8J!{y2J!{y9!zQ3!#PY2K!s62R!s62!#7`2F!|Af!{yy!y|ZZ!y|?RO2S8L!y|&M!y|%Qp+02PfVfRfN!y|:L!y|+N!#iN$f>f:Q8Np!#A</!z%Bf6!y|/4!y|&3!y|NL!y|&L!y|-2!y|42!y|;20Q8M!y|2M!y|9B!ylB!#NJ2S!s62H!z4v!y|w!#6o+R!#6o4S!#6o%n!#6o%!#4=$p!#=B'p!#6t&Hp!#3oIp!#7'/1p!#Wx/!#GC$!#6o/V!#6o@!{h:\!{h?TO2S8O!{h&P!{h%Sp+02RfXfTfP!{h:O!{h+!+Ob$!$=>$8!|J$!#Zj1!{r=f8!{h/6!{h&5!{hNO!{h&O!{h-4!{h44!{h<2Q8P!{h2P!{h9!z@3!#O\2N!s62U!s62!#7>2I!|0f!{hq!ykQ]!yk?UO2S8R!yk&S!yk%Tp+02SfYfUfQ!yk:R!yk+T!#gv$fAf=Q8!s`$!#a\6!yp8f9f5!yk,7!yk&6!ykNR!yk&R!yk-5!yk45!yk<3Q8S!yk2S!yk9E!y[B!#MM2V!s62K!y{v!yko!#6M+V!#6M4W!#6M$22!#6M%!y7%p+02Rp!#<u&!#T&$p!#3[Np!#6a&!$C`0!#FW%!#6M/Z!#6M7!{W:_!{W?WO2S8U!{W&V!{W%!un$Uf[fWfS!{W:U!{W+W!#g2$fCf?Q8Wp!#YN/!{aBf;f7!{W,9!{W&8!{WNU!{W&U!{W-7!{W47!{W<5Q8V!{W2V!{W9!z/3!#N_2Q!s62X!s62!#6t2L!{wf!{Wi!yZH`!yZ?XO2S8X!yZ&Y!yZ%!xx$Vf\fXfT!yZ:X!yZ+Z!#fF$fDf@Q8Zp!#`/4!y_=f<f8f4!yZ':!yZ&9!yZNX!yZ&X!yZ-8!yZ48!yZ<6Q8Y!yZ2Y!yZ9H!yJB!#LP2Y!s62N!yjv!yZg!#6'+Z!#6'4[!#6'%6!#6'%Xp!y4+p+02Up!#L#'p!xfOp!#6?&!$A<0!#Ek%!#6'/^!#6'-!{F:b!{F?ZO2S8[!{F&\!{F%Yp+02Xf^fZfV!{F:[!{F+]!#eZ$fFfBQ8]p!#H</!uhB!#eh$!{F'<!{F&;!{FN[!{F&[!{F-:!{F4:!{F<8Q8\!{F2\!{F9!yv3!#Mb2T!s62[!s62!#6R2O!{ff!{Fa!yI?c!yI?[O2S8^!yI&_!yI%Zp+02Yf_f[fW!yI:^!yI+`!#dn$fGfCQ8`p!#^Z/!yNB!#|a%3!yI%=!yI&<!yIN^!yI&^!yI-;!yI4;!yI<9Q8_!yI2_!yI9K!y9B!#KS2\!s62Q!yYv!yI_!#5a+^!#5a4_!#5a%:!#5a%\p+02!tE$!y1%p!#5f&Tp!#d?4!#33E!$>V0!#E#%!#5a/b!#5a$!{57e!{5?]O2S8a!{5&!%LA%!u4%faf]fY!{5:a!{5+c!#d&$fIfEQ8cp!#fs9!uZ8!$67%5!{5%?!{5&>!{5Na!{5&a!{5-=!{54=!{5<;Q8!%K}18b!{59!ye3!#Le2W!s62^!s62!#602R!{Uf!{5Y!y86f!y8?^O2S8d!y8&e!y8%]p+02\fbf^fZ!y8:d!y8+f!#c>$fJfFQ8fp!#MY/!y=B!#zV&!y8%@!y8&?Q25f2!y8Id!y8&d!y8->f2!y82!s8+!%RA$!&yI%!y?%!ug$<Q8e!y?/2Q8e!y?9N!y/B!#J]2_!s62T!yOv!y?C!uJ'!%Pd%!yL5!#5S+b!#5S4c!#5S%>!#5S%`!uM$p+02^p!yB'!#B3$p!#b{4!xtF!$<+1!#DO$!#5S/!+:{$!{8/h!{8?`O2S8g!{8&h!{8%!t~%fdf`f\!{8:g!{8+i!#bf$fLfHQ8ip!uLO!$3v&!{8%B!{8&AQ25f4!{8Ig!{8&g!{8-@f4!{82!s8+!{8%4!{8/4p!wt$8!'dT/4Q8h!{89!yh3!#L'2Z!s62a!s62!#6%2U!{Xf!{8I4!{87!y;,i!y;?!y3$j!y;&k!y;%!{@%fefaf]!y;:j!y;+l!#b6$fMfIQ8lp!#kc9!y@8!#xs&!y;%C!y;&BQ25f5!y;Ij!y;&j!y;-Af5!y;2!s8+!y;%5!y;/5p+02?Q8!'c1/5Q8k!y;'hQ7if1O2Q!#4<>!y23!#J72b!s62W!yRv!yBI5!yB5!#5L+f!#5L4g!#5L%B!#5L%dp+02c!uJ$p+02ap!#;m'p!#az4!xxF!$9u1!#D:$!#5L/j!#Cy$!{1$k!{1?cO2S8m!{1$!{-%!tp%fgfcf_!{-:m!{-+n!#ae$fOfKQ8np!u>O!$1x&!{-%E!{-&DQ25f7!{-0!'Kj$!u9>dO2S8!%U7%8!%U7%!w3%fhfdf`!u<:!%U7'8q!#]G$fPfLQ8qp!wYO!#sQ&!u<%F!u<&EQ25f8!u<,!u7$!}E:!u=+eO2S8!%K'%8!%K',2Ef9O3S8s!}U0!s;$!}U,9!}U/9p!~x$1YQ8!%N+%8t!}`/9Q8t!}`05!}`2!|X3!#F/2!#?~2f!~$B!~H3!#8t2X!~HF!}`I9!}`3S8u!}c/j!}c5k!}c&F!}c&hp+02g!uM$p+02ep!}h'`p!#]Z4!#ls6!yD2!$4G1!#@J$!}c/S8vf1!,9V'353ms!%ip$5!#7j<!%[]%8!%[],2Df8!#7j1!s8+!y;%8!y;/8p+02BQ8!%[d/8Q8p!y004!y02!#6R2]!y@Be!xxv!s6/U!y0L8!#7j6jQ8sQ8u!y6/8v!#3r>fO2S8w!#6,,!y5$dfjfffb!#3o9w!#3o'x!#ap$fRfNQ8xp!y[NM!$1-&!#3o$H!#3o%GQ25f:!#6,,4f0!#3mAgO2S8y!yU&y!yU-Gf;!yU2Hf<!yU&e!yN,<p!|:%!sy-hO!%6p%8!%=o/<Q8z!yc08!yc2!x[3!#DK2!#>?2i!z'B!zK3!#[}2!#4EF!ycI<!yc3!vV0If=!},/=!},/=!w1$!v]0i!v]+{!v]/=Q8{!v]09!v]2Y!vMBc!s62!%f_2_!vmv!v]I=!v]1!}5,!%wy42!%wy%2!%wy%2lp+02k!uF$p+02ip!};+p!#_>4!#n56!||2!$4u1!#@'$!#7E-!~m?jO2S8|!~m-!t]$hfnfjff!~m:|!~m+}!#Xs$fVfRQ8}!u'OQ!#mo&!~m%L!~m&KQ25f>!~m3!zU'Kf?!zU/@!zU/@!um$!uR0l!zU+!%7L/@Q8~!zU0<!zU2!y=3!#8Q2!#>k2m!{,B!~t3`!{,V!zUI@!zU3!vI'A!vI/A!w0%!vI/m!vI'90!vI/AQ90!vI0=!vI2]!v9B!&,\2!%eo1!~@4!vYg!vI+S91!vL@A!vL/!}y+3!%o{43!%o{%2!%o{%30p+02o!uG$!v\$p!|G+p!#[d4!#jM6!|02!$0I1!#;|$!}yKnO2S92!}y-!t]$lfrfnfj!}y99!%JM'93ff!}{'Q93!u'OU!#c~&!}y%P!}y&OQ25fB!}y2!zD%C!zD/D!u[$!u@/30!zD+4!zD/DQ94!zD0@!zD2!y+3!#<U2!#9-131!ztB!~O3d!ztV!}gID!zA1!v:'E!vg%!v:/1O2S95!v=&6!v=/EQ96!v=0A!v=2a!v,A2!&'+13!%Mq2g!vMv!v=IE!v=,!}V,!%g|43!%g|%2!%g|%34!}k$!uB$!vZ$p!{|+p!#Wn4!#fP6!{e2!$'t1!t:%!}VJ3!|u$7!}V,!t]$30fvfrfn!}V:!%28'98!#Hh$f^fZQ98!u'OY!#nX&!}V%T!}V&SQ25fF!}V3!w5$G!u]$!u303O2S99!u3%!z2-H!sK04O2S9!%,<$!zG0D!zG2!y/3!#<#2!#8l135!zwB!~F3h!zwV!zGIH!zG/!u{'I!u{05O2S9;!u{5E!u{2e!ukA2!%ii13!%>x2k!v3v!u{II!+AX+!}B'!%`M43!%`M%2!%`M%38!}W$!u@$!vE$!{h,p!#WM4!#bF6!{Q2!$#U1!#:-$!}BK6O2S9<!}B-!t]$4fzfvfr!}B:<!}B+=!#G=$fbf^Q9=!u'O]!#S<&!}B%X!}B&WQ!,Qu0!}B$!w3%!#B~/37O2S9>!ys5G!ys2!xK23!%hO1!#;@23!%<?2!}H3l!z;f!ysIL!ys'g03A<!yu&=!yu5>!yu&Y!yu&!v=$:p+039p!z+'!#8M'!#Mx,!#^S6!x#7\p!#@x/!#6H$!yuK9O2S9?!yu-!{c%f}fyfu!yu:?!yu+@fqfmfifefaQ9@!u'O`f]!#qF$!yu%!&E'%2ZQ!,2^0g03BcQ1VQ!#YT49?!#YG$9?!#YG,YfMfAf=O6g03DUQ1V!',^$F>S9AQ!#Z@<3:O2S9B!sw&B!sw&f0O2i361apB01!~j$2YfMO4Q1FQ31Q1\f!~o$YO2!'^\%!su+;O2S9Cf!-&%/4!s%I!&X=-!+zw$9DO1S9E!&RrA9F!#MX$S9GQ5UQ9!,8F$S9H!&a~%97!&b419:!sH&IO!&b,/S9J!&b0G6bQ9!'`2$Q!'@T'9BQ!'@G-9B!&c5%!t>$!s3'!'@G-!s;&!'@G29C!tj&K!'?t$9K!&c~/Q6k!sI'Q!'@/93<O2S9L!sm&!'VV%9M!'@/3!sI&!'@/73=O2S9N!sG%!'@/0!s<'!'@/63>O2S9O!sG%9O!'@/1!s?&S9PeQ9P!zI'!'?l%!'<S+7:!'>k1Q5jQ5kO3S9QO!'<a&!s[69Q!sB'!'<yCp!-0c%f2!&f{+!&g/N!'lc8!'8lAPQ7DQ7M!'-`'1!&h2Z7P!'+<G!t?%!',8$9FO2S9R!'']+7!'/iB!tVAu!tV$M!&iW2!srW7MQ3bQ!'po'!'/{B!'=/9!'0QV65!vlT5z!va,6g03Gb!sY7O5!'/_&!&l#F!s+$LQ!{u+!#6^$1!,yp$1Q1Xf0f1!#6M$1!x7&SO2!~5%5tf!'KH$f4!'q=%|!#QS&!#3[$1Yf3Q5RO2f4!si%4f3!sH$!'-X&Q3OO2!'&`F!#8@$hf?!~L,JO2f>p!#X\&b!,S;%<Q2jQ6c!tO+!sV,IO2S9T!t]%>!t]%>Q9TO2!+z=$OO2e!sh$m!s+$n!s+$o!s+$!,|>$!&}W%i37!&|R$33pB2137i38!s7&4!s7$8i39!s7&5!s7$9i3:!s7&!tr$3:i3;!s7&7!s7$;i3<!s7&8!s7$<i3!,|r%3!x$$3=Q!#<679!$xu$S9UQ9!$xx&S9!&h&$9W!,Pj$8!#<4$!}?$GQ9!+&6,36g03HF!s~7!%8}$S9XQ9!%9$,2[fO!w8$fCf?g03J>Q!sH$Q5TQ5UQ9!'P'%!#;?%5!#;?29!#9C/!&vCS!+%%+Q!+$X+!'<3;!'}kC!'|:+!':6A!'}W4=Q!,'t/9YO2Q3bQ!'{^+8!&v4O67Q69Q1XQ9Y!&v10!&v73p+02a!{9,CO2S9Zp!$=w&[O!',q$<!zW%!zL%!zA%!z6%!z'%!yx%!ym&!tD%9XO2eg03L7O5O7Q1gfOO1g03MjQ9Vp+02\fPp+03?!xl%Df@Q5PQ!z4$Q5TQ9HQ!#@KJ6Q!'|p23DO2S9[!'|p&2bQ9[p!#~{&\!'|s-!uIJ!#DB$9L!'|<-9UO!'|<,9LQ!'|7,!sB'6>O5O8Q1h!ub&O2g03Ob!|,7N!#F0%N!|&-]fQp+02KfEfAp+01IO7Q1lfQ!vg$Q^p+03Bp+03A!vg'3>p+03=p+03<p+01Cf~fz!#Ik$p!#]08!#gt%!#[V$fjffp!#S<-!#h0,!#s?6!#J@2!#fJ&p!#Q:0fR!uC$Q4Lg03SaS9\Q2rg03URS9]g03W?Q4!$>x%9]!#jZ$^Q4RQ1JQ2<O1S9!sm$!$RY%N!%Fq,!&}5$1PO2Q7]!$z/9!#Bp$!s/-!$Mw'4U!#r8%cQ1Og03XlS9`f4f1f2f2!,843!#IL7!&zi&!,@k&!s$;S9a!#JW9=!t174Q!#JBDbQ2HQ1^f3Q1JQ4oO1S9cf0O;S9dO4!#FH$g03Z_S9e!{~%!#;w$JQ2RO1S9f!#G-%S9gO2i3>4tailpB013>O2i3?4wend!s6$?O2i3@1e!s3$@O2i3A4mod!s6%AO2i3B5flags!s7$BQ1GfSO!#Oh%!wSVeQ1OQ!u:$9g!$LR$3>!s-&?!s-&@!s-&AO2!t,Tf!t,$`f5!xU&9aQ!vi-!va%!v^'Q!vY+5O2Q!vQ+!tdCQ1GfWO1!$iu+!teFh!te&7!teP7!teI!tSKi!tS&8!tS64!tS<8!tSGQ1Gf[!v2%!tTCk!tT&:!tT66!tT<:!tTA!tBBl!tB&;f1f3f3!tB07!tB<;!tB?Q1Gf_!uh-!tC5n!tC&=f1f5f5!tC09!tC<=!tC9!t19o!t1&>f2f6f6!t10:!t1<>!t17Q1Gfc!uF$!t2131!t2&@f4f8f8!t20<!t2<@!t21!sx02!sx&Af5f9f9!sx0=Q9cf1!sx7A!sx/Q1Gfg!t|$!s|+4!s|&Cf7f;f;!s|0?Q9cf3!s|7D!s|/g03[=S9h!#9^Ufo!#5-O!s-$BfEQ!t;0!t2C!yh'I!#3LOI!#53NfA!ta$!tXCm!tX&H!tX6D!tX<H!tXGf=!tP0!tG2!~$'Gf1f?f?!tG0C!tG<G!tG?f9Q9h!t63!#4T&Ff:f>f>!t60B!t6<F!t67f5g03[WS9i!t&&j!t&&Ef9f=f=!t&0AQ9cf5O;S9j!t,5E!zk2\2S9k!#dh$Q!#dc@WO2S9!''a%9l!#dc,!tq$6p+036!tf&jfLf1!wC$!#Rn$O!#dJ+2y!#B$$]dS9mg03^DS9n!vD@6O;O1O1!#cv$fMf1g03_kS9o!t+,1O2S9p!#V+$!t/$Q9mQ!'9SU!s%~!s%~!s%~!s%~!s%~!s%~5gQ7!,k1C!s$~!s$~!s$~!s$~O1O1S9qO1S9rO2S9sO2S9t!#>l$!~q1!#Nl1!'IH+O1S9uO2S9v!#p`$wg03`RS9xQ9pQ9t!sm3Ff0i3C1xpB013CQ9uO1S9yO2S9zO2g03a;S9{!sa$pQ2Vp-0Q9pO2Q1H!s1%Q9pO3eO3g03aaS9|!#6h&\!t$$!s{&!s4$!#N]$bF!#dI$0O2O!+Vw$!#6o$CS9}f1f1!-6m$!#5Y$~Q9sQ9zg03bdS:!'l362y!t50!s18!sJ$!sS$!#vN%cJ!t\+cmQ2y!t\&4O2i3D1m!s]$Di3E1n!s1$ES:1!vH$O!-8Y%1OO2Q9rQ9yg03dQS:2g03e6S:3!tg,9mQ9m!t_::3!so&9mf0O!&w-&CS:4Q9qQ9u!sD'uO2O<OBO<O6f0O4Q9w!+U~-3OO2S:!#ac/:5!'Y293Q!'Y2[!'pQ/!'Y83p!wr':6!#b&B!'|\P3O6S:7!#pYC7D!'vD/!w`$!#p=%uO2O3!#lY'!#c+'!#qj963!s@<!to95!'~MC!tl$!#qg/S:!#cYHF!s+$R!s+$S!wG02jf!#}Q$Q!~<%Q31f3!+_o$!#mh$S:9!#cy3!'o|/!#am1a!'t/$Q1\f:p!#`>$!#?k%:O2f:f8!#aqTi3F3Ha0!s3$F!{C%!#j]&O9f0!+48$!s$%i3G2H!u^$3Gi3H2Hc!s2$H!-=}&101!-=t$!-=}'!st$@!sL$>!->K1!sL$13C!sL1?!sLH@!sLHA!sLHB!sL=!#Q`/^g03eUS::!$18'!$,|$g03gES:;!,kw1:<!+t{,2^Q:;!$1p/[!sS/O4Q1cfSp+02!%D6%S!sa,`Q::Q!st1aQ:;Q91O4Q!#H`'V!sL1fV!t?3_!tl1=O4Q!#HH@9Z!#H;%Z!#H;3S:>p+02b!tD'f8!#H>-::!#H>/::Q9mQ9nQ:!+w=$!#Go$9f1Q!#Gj+J!#bN?=Q!-2r;:?!#4}$@!#;j':?Q9mQ7BO1S:AO2S:BO2S:!$M1%!sN12}O2S:D!}>%EQ9xQ:@Q:C!sL2!#:9-}O1S:FO2S:GO2Q9{!sW$@!#<V%:@!#<V'!s=$O3eO3Q!#<Q<!#</%9~Q:BQ:GQ!#;x^:1Q:?!uJ$!x?$:?O2Q:AQ:FQ:2Q!#;/K4Q7BQ2}!-MY&}O2O<S:H!#:r,:EQ5U!$/X':I!#:Z%9C!#uM2N!#:^5S:J!#:ac!#:W[!#:<T!vc$7E!#:46!#8gm!z>%Q!#8VQM!#8V$S:K!#8Y&2kO2S:L!}7$?!#8\\!#8U8!#31%!~U-;Q:=f8!#ar%!~U%;!~U1;!~U&!#43-`!#5L/!~lJ!'jo-!s/2!s2$9D!~{9!#3,-M!#3,$N!~7,MQ!~}%!{-$P!~}&!sF0!~}%Q!~}%R!~}$NQ:P!sL2!~m%S!~m&NQ:N!~m'N!~m,NQ:N!~mNOQ:S!~mdM!u:$!~m%M!~m,!~+0RQ:IQ!}L~!}LwM!}L~!}L,Q!}LK:KQ!}+&M!}+sO4i3I2G!#<c$Ii3J2G!$~6$J!#@A'!#BO4+02Q!-ay/9\O2S:TO2S:U!#_u%!-/~%8!|&%VQ:TO3S:WQ5UQ9;!#8%%X!#8%&;!#8%2>!#8%7Y!$%AHE!v3MQ6F!$3c$@Q:UQ:W!-cs%:!#O;$!+sR+f0O2S:Z!-cv3:XQ!tdJ!+ven!zd&VO2O3S:[!-d?V6C!sf$S:\!-dB8!$-dL!+vm'!sv%]!-dc-:T!-dc+g03i7fRQ4LQ9\f>!/+S,3jlQ1VQ4LQ2qQ9\O1!-bi&!yC$!$Hd%:^!yC':!yC3<!yC8_!+}g~!+}g-!,$=G2H!,$=/!w%RHQ4L!vn$!zb7:Z!,:r%!zP~!zP4:[Q3bg03lSS:`!#68+1^O2S:aQ1;!#6;'!v4?:\!u1$!v4Y:]!sc$!y|1O7Q3sQ9\!-iY59\!-iY09iQ!$AG'2HQ4QO!+fg$Q!ye&S:b!#mq&IQ4QO3S:cO2Q3OQ9iQ:bQ:cQ:^Q:_!w#0!w?0!w3N!+RG\!+OS%QO2S:d!$F3G:dQ7DQ!w}%:aQ1@!#;/-!wt;:b!wlUp+02BO4Q2cO4g03m6Q1!$ox$YQ9!&4m%:e!#Bj+!,;p'!$3>&!/cZ$p+03B!$5T$\Q:eQ1YQ:eg03njO2Q2rQ1<!#zw$!s1+3!s1,!sG-1!s1,0!s1+2oQ3SQ1<!$]r0Q9^O:!-u{$BQ2\Q2gQ!-ov%O1S:fQ1FO2S:gO1Q2XQ:gQ2`Q!s<$Q4RQ9_!$rh%3yp!%%t0f2!%_z$!%5b%0p!%Uo;$1Bi3K4ROD1!vg$Ki3L4RCS!s4%Li3M4ENV!s4%Mi3N4OUT!s4%Ni3O3AG!s3%OO5i3P4INI!#=i$Pi3Q3FR!s3%Q!#YG'!-pF3pB012@i3R3ST!sS%R!-ps<!sS'S3M!t5&S!sSET3WM!sS%T!sSEU3MU!sS%U!u&Cfl!-rv411!#@N3B!#Z7&2v!#Z]Bi3V2m!tL%V!sREW2u!tL$3W!sREX2u5!sR$X!sREY2u!+,I$Y!sREZ2u!+,f$Z!#]1F2|!sLH}!sLH~!sLG30!sLH1!u`E[2u!#F6$[!sRE\2u!x4%\!sRE]2u!s2$3]!sR=i3^3MID!sM$^!s+$5Q2?Q7^!$pg'1m!$ip31n!&Ed%I!$ip$!'-j7!'@8+!+@,TLp!+G9/!+@2$!%SZ/!%Hr'pB1121eO7i3_4RSHFpB213_i3`2FZ!s2$`i3a3AW!#3R$ai3b4His!$@l$bi3c4Hckp!s4$c!}MCi3d4Hrm!#fH$d!sTEe4Hr!t8&e!sTEf4Hrfw!sT$f!sTEg6Hrrea!$Bt$g!sVEh5Hrwc!$Bu$h!sUEi4Hrpf!sT$i!sTEj5Hrme!#se$j!sUEk4Hlay!sT$k!sTEl4Hini!sT$l!sTEm4Hshb!sT$m!sTEn4Hri!x>%n!sTEo4Hgot!sT$o!sT?!$Ze$p2Rq!z2$pi3q3KH'!s3$q!|g%fp!|d1fqQ4SfLQ1~!-0K'gff!-U>7OfKfJfMfL!$ri4!-7q4!$OU$!/-DJOOfNQ2UfMQ25fL!$x[-ei3r2Hu!ur$rfb!/-5M!/+k=KO2fHQ!/+</4J!/-1'!/'u%40[S:h!/'u0!/,pE:h!t'9f!/+}242DS:i!t-Ui!t-Ci3s1dn0113s01071112B1112C!s'$01!s$%fAO1ODO8!t4/kQ28fFQ!01T%:fIQ23!0$}3O7ei3t3RRF!w[$ti3u3RRS!s3$ui3v3RG!#8L$vi3w5RGimg!s5$wi3x5RGstk!s5$xi3y3RO!#8P$yi3z4RSh!||%zi3{4RSlo!s4${i3|3RC!t/%|i3}3ENV!s3$}i3~3FRM!s3$~i402MIpB0140i413SSP!s3$1i424SPH!sA%2i432KH!s2$3i442LO!s2$4i452ST!s2$!+EC$3fM!z+,i462S!ug$46i476canary!s6$7i482!tz%48i492s!}`$49!te$Di4:2f!~H$4:i4;1!sk%!#^&$!/6L$!/X,$!/_i${i4<3s11!sK$<i4=3s1!vl$4=i4>2s!s{$4>i4?2s8!s2$?i4@2s!xx$4@i4A2s!u%$4Ai4B2s!uA$4Bi4C2s4!s2$Ci4D2s3!s2$Di4E2s!yM$4Ei4F2a!sn%Fi4G2a!sn%Gi4H2a!sn%Hi4I2a!sn%Ii4J2a!sn%Ji4K2a!sn%KpB012!zX%0i4L2!%]^$4Li4M2s!uB%!wx%!#?b$!#BJ$4i4N2tp!sD$Ni4O2g!s2%Oi4P2s!s2%Pi4Q2ra!s2$Q!s\$si4R4r!yh&4Ri4S3RNG!s3$Sg043meo").
Qed.
End Fprintf.
End CANSEC1.
