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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AU_A04_walkF () := KReplay.lz_vm "#%&GI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C56Stdlib6ZArith6BinInt1Z2lt!u:>Z01!s`>e!sB<3add!s}@!ulH!tJ=3pow!v125Logic2eq!uc>6modulo!s`83and!yW^3Lib3Mem7mem_invC:!zH[D17b4DUAU6DAUImg5psegs!ud9or!ud?shiftrC;!tXd3Tr27ShadowA3SHB!vD`4Step8rw_cellsK!{?;4list02I!t9_5Cells4cell00K!spk2!u&B1!t8l1!zMaArr4u8roC!#4v?7Z_to_bv!#6:f3rng!}k=sub!sC=mul!ud`5Frame5munch!#6+;4prod!#7\-!sF81!tWgwmono!vrg4evtF!t``6MState2MS!uOf3mkRC<!#3Yg2Pf<AU_A04_walkF>AU4_RET_PARAMSK!#;:B2!uE`8PropExec7seg_rom!zZ<=!#6G$_nonnegC!#947iff!s?86eq_indK!#:K:1!#7Eq8shr3_add!uD<>pow_pos!uE&!#9O74True!#9Q=:pow!v,+!sJ&9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!v#$!#@c-!#6h70K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#<Z=!ur$!t8J!sMJ5!wO<8B!uu&!sH6!z|-CZ!sT$Checker_sou!x+?bool!#:'>!sF$1!t@A=!t@0C!zt<4find!#4P78!#4P$_r!#=2<div!~i=mul_div_!#J,=?!#6?%div_pow2!#9}e:munch_ref!#>uf:wmono!sta!#=I$StepF<sf_evtF_stepK!#PTC1!#C#@D!#C#%_obligation_1K!#S795Riscv5Instr5instr08!sRHaluop0!s~B7Prelude4tree02!sSO1!#=eC1C!#U[X:fetch_word!|ZB2!t0Z8is_ecallI!w<M0C!v;ADecodeC:d!s-$_any!#@\`!z7$ast8sf_congTK!ubY>!#YI&result!w\=!u>%3Sem5alu64C!x{Isext!#46;trans!{tA;bv_unsigned!#D-h8alu_addi!#R5dD!th'_!}j'!#XW/!#B@3!{{-5Lists7ListDef6Forall02!#94;3nat!#^/h6acc_inK!t8@2!sEA1!#65f=rng_acc_litZ'!#@DE5!#?#D3!w$C1I!sGB0!#6iM7!sRHmsize04!#4;Y<write_to_mem!#Uw`Mem2wa!#\/<of_nat!t2d3le8!#53h@sf_install_store!#32@6!}7%!w/K6BvBase=!}r$le_bytesI!#5UC4core!y=C!sO,1!v%m!uy$8_direct!s}i=sf_addr_zto!#[Z]!#6_/9b_addsex!trj6!tr$!vfj7sf!#C~kBeff_fp!w^%_intro!y+E3eff!#6>h;sf_acc_conv!#:jd>!#ey&_boun!#<Z`!#c[$:!su%size!#<Ye!#k/%!w3&c!}c$!s}eA!ul+!s~%ok!uof5c!ujd!so%7cell_!#79a!sq%6!vPk!y>,writ!u\g8!u\$up!z2a3TacA!x3%lb_of!{,&!#KL;length!tAku!tA<!#aN+sy!#bR<9add_assoc!t`d5dfa!#8ma3Tac?!|w&tx!#50%!swc4ib!#]4$!v=63and01!vX87f_equal!v6eib!~=c3Tac9!v6+!sqd@!|Y+frame_h!y534Znat5Nat2Z9i!#f@&!#GOE6!tiaMem:!|,%_le8!zr<7div_mo!{W93not!#k$<mod_po!#9a&!sM@neg!sM25!uj$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!v>_9LiaTuning9zify_done!w[F9!yFd<u8ro!yB'K!#a^?!#jv/2!#d=C5Psatz06!sOK4!#NH=3Pol!~E/!$+=53!t6K2!u\N1!v~d6wds_okI!#3pcwdesc!$#ia!so-!uPe>!#dm$!#PY$w!#CcaFrame;!#dq$!#>Bd!#JU'6v_srl!#Z4`7ZBridgeBinr64!#\#'_lit!s~h6zr_lit!#W-D7!#e[M7!#_1Iz!#Mhc!#^A/srli!#X:M9!tIi5!#TQ$!sr_4StepF!#_a6_r!tsi7!#aY%!v=N:!}ZaArr9u8ro_read!#r5'!#]8$4List9nth_erro!#qn<6to_na!#<d<7add_0_r!#\wY=ov!tl$_!#Jgd!~R/addi!#Zu@9bv_!#g#%!sN@:bv_extrac!$@2>N!#n7L!#[g%@!#[b&_to_word!#B<c3sxb!skdAsext!ug'!to$!wZa!#Xp&<sf_load_goal!{hN6!#d;M!#Zki?!#aV,load!#6GH9bvmap_se!#6L\!#Y|,A!#[K%!vQ$!#[JE!vR05!sRG;branch_co!#M;$!uZG6bv_eqb!w,i!#sj&!#rzE2w0!zDm!un&pc!#3slndi!#5v;4lan!#3iA7bv_wrap!#=tM:!#=Im!u5$!su_!$=q%6w0!#AIc!#=h-!$Bkb!#B=&;zr_lan!#C6$!z&D7!$,a%!#3~Hulop!#3~b!ui+m_mu!#5rNB!#?~iv_slliw!zcA8bv_swrap!#>h<shiftl!#~%H32!{TN3!szFlow3!$Bjjw!v/%!wQN<!tHi4v_!#Bi=3lor!}_gA!#L0-!#4$R!#I$i6alu_or!#33klu!#CvEconca!#4Ojb_lu!#LYN1!}dladdiw!{Ql!st$!u>N;!#7;g6zr_!{5c!sr':zr_mod!$4md!#=j,subw!tkh9zr_!$?`$!|sN!#4wi6w!u>$!xKN=!v_ml!#Yla!#@30!sum7!#[X$!|Om!ste!{/,b_shl_shr!#fyE3!$?/Z!#z3g!$0b%4C3!#6t$7tactics<!#ph%_help!t0`4Step=wa_of_!$aUb!sv+D!#}13!#{Pb!#z^$!st%!#U#$4'!yraS!$/m,!s~%!#S;K!#Rg$3!xHd!#q`+4!sr`!#?X%;lit_add!#cm$!#4<K3!vfi:sf!$C[$MR!swi7sf_btgt!$uE=N00!#?v@5bv_eq!$cKy=checkZ4!$US$!#E#<eqb!tPz7!tP&!#JL<eqb!uw}>mod16385_clang!{&g6ret!#V4b!{u'!sq%_even!#t:M3!#8cE7!#m\D5!$eD75False00!wWz;!$ju&U8D".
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
    ltac2:(KReplay.run1z (kr_t_AU_A04_walkF ()) [] "#7r;p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp'2p'3g0000S10p-0pB1000g0017g002ES11g002hS12g003FS13Q!s%1g003kS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g004PS1<Q11Q12Q!sP%=O1S1>O1S1?!tM%S1@g0052S1AQ!s%0;!s%ng005PS1Bg005lS1CfNO2g006JS1Dg006fS1EfOg007CS1F!uh27aS1GQ1GQ!un'HO1S1IO1S1JO1S1KO1S1LO1S1M!s|$8FS1NQ!sm&!sY&O!s6$G!s%-!sB,PO1S1Q!s2%RO1S1SO2S1T!sr%cS1UQ1Ag009=S1VfP!so$!vi$WO2Q1CO3g009]S1XQ1DQ1CfPO2Q1B!sO&!u<%9!t'%YO1S1ZO2O2S1[Q!s%'g00:8S1\g00;AS1]fV!tH$<QS1^!sy$EfVQ1MO2p,2S1O2!s:%!s3$Q!vJ0!uN%!xy$_O1!s$'S1`O2S1afVO2O2Q!sz'Q1Eg00<kS1bfW!v;'!v/&c!tO$=KS1dO2S1e!sE$!vD$fO2fW!tQ'fW!te$Q1e!t$3Q1bfXQ1cO2Q!si%gQ1f!u71aQ1gO2!t7$>^S1hQ1]fZQ1EfY!t<$!{2$i!sE$?iS1jg00@IS1kg00ASS1lfTO1g00B]S1mQ1kO1O3O4Q!sm%[!v=?!|B$nO1S1oO1S1pO1S1qO1S1rO1S1sO2S1tQ1jQ!t9$C=S1ufTO1Q!t4+S1v!t7+\!t7<I!vg%w!wI'xO2S1yQ1vO4g00DGS1zQ1]f]!vJ%Q1Ef\Q1iO2!vR,!tR$>g00EMS1{Q1=Q1CO2S1|!tY$>!tY%}!su$F3S1~f_Q1Ef]!sl&F!u_%20O3Q1~f`Q1tQ1W!s3%aQ1y!s3+b!tP,`!tP4F!y$%3Q1@!~14UQ1;f3Q1{Q1:g00G;S21Q1Vff!s]$QO1S22!sj-2O2O3!s\1!sT&f!sB06!sB+Q1Effg00GXS23Q1Zf!y|&F!}t'!s%/Y!{V-2!{+%25!t#%g00H5S26Q!y[$I>S27!#58$O2S28g00I^S29!#5K&y!xA9!xD%HO1S2:O1S2;O1S2<!t?'=O2S2>O4S2?Q1jQ28Q!sw,t!sw<3!|b%2@O1S2A!u5,BO2S2CO4S2D!st4Efj!wl$S2E!s3&!s{+nO1S2FO1S2GO1S2HO2O4Q1mQ28O1S2IO3O3O3fkf8!v1$J>S2JQ1]flf9O3Q1\Q1]f:O2!{@&;!v$$jQ1kQ1u!wY'Efm!tK$O2!{w/!{t+<Q!|H'!sZ/!ys&n!ys2!sj:=Q1Efo!uY&K!st'lf<!sT1g00KGS2LQ1]frfsg00LPS2Mg00MWS2N!zT+N^O2fgfffefdfcfbfa!sA%!#47%S2O!s6%fpO2S2Pf<f;f:f9f\f[fZQ2P!sD&mO2fYf=f<fXf;fW!sj+v!yZ$QfVfUfTfSfROOp,1F!ur'F!yQ-G!s/1!s>+!s2-2F!{',!s$9S2RO2S2Sp,2fcg00PDS2TQ1!zK$Uf>g00PfS2VQ1]O1O7O4!#=w$!s+Si203y14pB1120i213y13!s3$1i222w8!s2$2i232w6!s2$3i242w5!s2$4i252m'!s2$5g00R4fbQ!#9G%R[S2W!#;k$Q1b!s>&!#8]%Cfb!#8\%S4S2X!{S$!yO$cQ23Q1WQ20!sR%cO2S2Y!sF$U!sL,d!yu,f0O3i261zpB0126g00SPS2ZQ1AQ2YO2!#:<%c!zI%20O2S2[g00SjfcQ20g00UBS2\Q1OQ1SO2S2]Q1B!u$$OO2S2^!u6'SO2!s?'TO2!v^/S2_!sK'!sY$`g00UjS2ag00VFS2b!t&%f1O3pB0!w7$72Ha!t}$7S2cQ2`Q2a!si'!t'/!sF$dg00VjS2efeQ1WO2S2f!v`&e!vj'!s>&g!s4'Vfg!s9$!tv3hQ2e!#4J%Wp,3S1LO3S2iQ!s`-!sE'O2S2jO2S2k!sc'l!#4B&mg00W[S2mO1g00XGS2nQ!s3'gS2o!w@$o!#Az$YES2pQ1Af2O2S2qf2g00YcS2rQ1AO1O4f1Q!s2+S2sg00ZAS2t!s8$g00Z_S2ug00[CS2v!s;'[nS2wg00\MS2xQ2xg00\mS2yQ2uQ!sL&Q2wQ!sB$Q2yg00]MS2z!sB:^1S2{!t{%^\S2|!uY$CO2S2}g00_?S2~g00_fS30!sA$5O2S31O4g00`IS32O7Q2TQ2xO1!tN:Q!tI9Q!tD$Q2}Q2~Q!tE&WO2S33O4Q32O7S34!t$,!siE!tm&4O2S35!si+6O8O8!to`35g00`iS37Q2}!s~+!sza!vy$aPS39Q31!sz+:!sz+38O8S3;O8O8g00b7!sq,yO2S3<g00bYf0f2Q2Zg00cKS3=g00ckS3>O2S3?Q1UQ!s9$dKf0f2O2Q3>O3dg00e!#>K$Cf1O3O4S3@i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!}t$;i2<4__x2!s4$<!|/'!}S$1O2S3A!|i+!{g$3B!}F/!#5#$f1Q1CO3!#3b$f3O2!s=&3!s=$!#7Z712;!s+$<f0fhQ1Vfh!yQ&Cf2fGfIO5i2=7__arith!u,$=i2>8__sat233!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$AQ2]Q2_Q2cQ2dQ2fQ2hQ2iQ!~z&m!~e$Q!~m&Q!~W%!u~$DQ!~2&!|2[39Q!{<-E!y@,6O8Q3<Q3@!x-%!wz%!wq%!wi%!th$!vz$0O2Q3A!vd/f0fhfIO2!vB%!v6%!v&%!uv%!ujC!ug3!#4x$!ub,!~WK20O2S3F!uV&!uF;!#7J%20O2f0!u%AO5O6!#;v/c!#Bm,2[O3g00eVS3G!#5O$f4S3HfdQ1NQ1O!#=<'!{0$23Q1Wf0O2feO2!#<P'fQfdQ1W!v81eff!zF&I!{Z&fO2!#9R+3C!#:,13J!vfj39Q!#64'!v[=B!#;o'3K!v^D3Q1bfd!#?d$3Lg00g5!s5$!uh03IQ!u:l!#8S+cO2!xwI!#A3$!u?/S3M!uB7O6!x8+Q3LO2fdO2Q3GQ1;!#F83!#F2'G!#F20!#N@1GQ16O1O1S3N!#F-/3OO1S3P!s6,Q!s1,RO2S3SQ1;Q!#I>$hfiQ2MQ2Nf^f]!#HP$fYfXfWQ!#Ht'bO2S3T!#H=+fQf!#Hq&fO2S3U!s3&!wl$Vf!s]&!#W%$3!#I,%feO2S3Xf!#JC%f!sB$YfMQ2QfLfKfJfIfH!#I>$f0p,2fcQ2UfgQ!#G},i2B1b!{b$Bg00g^!#Nd&!#Oc'!#Nv6e!}$&EfeQ!#N[%!#NS&S3Z!|%%6Q3Zffff!}F$hlQ1]fgO2Q!#Ng$gfg!s>$j:S3[Q1]fifjQ2Nf_!vN1Q2OQ3VfW!vD/!ua&gO2S3\Q3YfPQ3WQ3UfOQ!v$$2QfM!us'!#L1%3S!ur+h!ur'g00kKS3]Q12!#Z?$3^!#T=&G!#LA3G!yA:!sJ2!sm$!#]D'S3`O!#Lb23a!s95bg00knS3cQ3^Q3bO2O3S3dg00laS3eg00mMS3fQ!ty&PO1S3gQ22Q3cQ3gQ1FQ!s{$2O3Q3]!s8&2FO1S3h!sI-`!sI,12!u%-!#V]$3iO1S3jO1S3kQ1i!s^$k!#R}$3S3lO4S3mQ20Q2Mg00n9S3nQ1;Q!s+@g00nf!#O5$3og00oSS3pQ1;fIO2Q3oO4Q!s5%SO2S3q!s8/YO2S3r!sr'o!s<&O!s]&S3s!sP+]O2S3t!tJ1!sV&Q3!sm$u!t#-!#UP+g!#UP%S3vO2!t73M!t7+wO4!t9+_O2S3x!uc7!s^'Q!s^+y!t>&2OO2S3z!sO3N!sO+{!t,+[O2S3|!u@:W!sW+}!sU&UO2S3~!t#3K!sN'40O4!u2$2U!wk=!s\'R!s\+1!s8&XO2S4!v63Q3!s=$3!sR&!v8,\O2S45!t&9P!t&+6!s8&VO2S47!sN3L!sN+8!w:-^O2S49!u2>Q3\!s_+:!s9'V!xA4Q2!wb+4;!t++ZO2S4<!s~:U!sW+=!sU&TO2S4>!u/3J!sN+?!w9%O4!#Y'9!#8|+O2S4@!#4?4O7Q2ZQ!#oG$3^O1S4AO1S4BQ3pQ4AQ3dO2S4C!#Gi$4Bg0105S4DQ1]Q3SO2Q4CO3dQ2ZQ3=g0117S4EO2S4F!#JL&11WS4GQ3dO1Q4E!sR&1<Q27g012WS4HQ1AO2S4IO1S4J!tD$IQ29Q!s?$Q!~^$O4O2S4K!tR&Jg013CS4L!s{&KO3dg0144S4MQ!#p7%15CS4NQ10Q2M!zI=!s+$4?Q4>!}e%4<Q46O4S4OQ!xn+4!w~'0O2S4PQ3{!y@-`O2S4Q!su11Q3zQ3sO4Q!z\,}Q47Q!yz%S4R!|/E!#4F$S4SQ3rQ4=O4Q!#3u+!~D&fWO2S4TQ!#34&!#3&>!#:Y%hO2!yM+UQ3uQ!zT%!~]'4:Q3~Q!}z'S4V!yj&!yK-i!#=X,2i2C1tpB012Cg016KS4WQ3fQ3\g0173S4XQ3kQ1:Q3lO3S4YO3S4ZQ3vg017^S4[!tA$Z!#5s'g018<S4\!sX$\O2!#6%%!sW%8fS4]Q3\Q3k!su$g01:5S4^!#6P&6O5g01;LS4_g01;hS4`Q27!xx%<IS4aO2S4bg01<hS4cfiO1Q29!tO$!#cR%Q1yO2S4dg01>3S4eQ!s%7g01>RS4f!#</%4gO1S4hO1S4i!s9'jO4S4kQ1mQ4bO1S4lg01?1S4mfi!#mG$Q1yQ4jQ1Wf!},%!#WG%4nQ3?!#Ip2i!sB&o!#Ip%i!#Ip-1Vfk!#\~64p!#PK<!#PA+g01@CS4q!#PFSg01@gS4r!}R$5!#H,&xO2S4sO3S4tQ2~Q4t!#H;&!#Hp?!sl%4tQ33O3S4u!sa$u!sa&!#Hx<!#Q9,!#x|$Ef0!tQ&vQ4v!#`N%EQ4v!v^&wQ4w!vF&12;f0!#i/$1!#KtA:g01AJS4xQ4bQ!yK%O2O6g01AkS4y!s<,Q1j!s3$kQ4lO3O3Q!#E0$jfk!#3t6!#3a5!#>_+h!#>_&4zO2!#3q&4QQ!#3:&4VO4S4{!}M<Q3]Q!#D~5!#K27!#E57!s>/wO1S4|O1S4}!#De,4~O1!s$AS50Q!#E'$50O2O3S51g01BLS52g01C8S5!#D`,1nO1S54!#D`+!t-$!#E'+!#EF-!tV$!sA'kQ1x!#D^&x!t5%5O4S56!#D^$Q!vD&!#NJ5!u{-3PO1S57O1S58O1S59O1S5:!uA+2S5;!w''g01CdS5<fig01DhS5=Q1EQ1yg01ElS5>Q!~v$2S5?O1S5@g01FLS5AQ4zO1O3S5B!#69+S5CQ2ZQ!#<Q'5!s^$D!#<Q&Q!#<L$4@O2Q5DO3dQ!#<<&Q4GQ51!#<7-!#;w4!uw$O4O2S5E!#;w&Q4L!s^%5E!#;r$GQS5FQ1]!tb'!uK$HhS5GQ1:Q2OQ!#7c'55O3O3S5HQ4jg01IMS5IQ4jQ!#7O$4zO2O2Q5BQ1@Q4N!#=k$JJS5JQ1@O2S5KQ29Q!s4$g01K3S5L!#;><!{z%0Q3~!#<|$3|Q3y!#:y-!#AJ&!|>,i!|>'5MO2Q3s!#=1,aO2S5N!t&1SQ3zQ46!#<=/}Q!#<3'!#=-C!#>f-:O4!~$-1Q4!}f/!sd8!#<y-i!#<y'Q43!#<v$!#>l'4U!#>l+!#C_'!w`%4@!ur&20O2S5OO3S5P!z`'O5f!xg$i2D1xpB012DQ!#A:$5CO2S5Qg01K\S5RQ1]!#:,%!#y^%fa!$&{/5SQ4f!s='5HQ4zf<!#DR&kO!#H|$!s]'!u>$2ZQ4aQ4jO2S5Tg01M3S5UQ5HQ1yQ5?Q!#>&$5H!w~+!yT&2OO2S5V!}v%2Q4dg01NGS5WQ2OQ3k!z:$Q4^!#pL%xO2O6S5Xg01OWS5Y!s='Q1xQ4f!#<;&xO2O5O5O<g01PdS5ZQ5QO1O;g01R2S5[Q4cfjO1!{A$HQ4zg01SIS5\Q5L!#39&!vp/O1g01T1S5]fj!sW$dQ4jQ5Xf0O6Q4_O7g01UAS5^!vr+5Sf<O5!#:9&CQ1y!#:/'1yQ5>g01VRS5_Q5S!#3j$!#aW&FQ19O1S5`O2S5a!#wn$1W`S5bQ1!tL$!#3w%!#pW$5cO1S5dQ1uQ5MO1S5efCQ4_g01Y7S5f!sY%!xQ/b!xQ1g!xQ&b!uX$ZKS5hQ5eO1f=!xX8b!#52$i!#jh%!sE%g01[TS5jQ!st$O2Q5iO3e!x|&5h!s^'1O2O:O7!$%U$Q5<fjQ5dg01\_S5k!tC$O3!uc$]iS5lQ1]fk!u00c!u01m!u0&!s=$!$%Y&2EO2O1S5nf>!u68c!u6%o!u60Q5jQ!su$O2Q5o!u13c!we&4_O;!$&7$Q5<fkQ5@Q5kQ5n!$1J$yg01_:S5p!sp%Q5n!$&9$1`FS5q!#Cz&C!xg%aYS5rQ1>Q5!$+@0k!$+@'!vK$1f2Q3?!#b?$1CQ5cO2S5sg01b9S5t!sz/Q!su8l!su2S5uf3!sx,EQ5cQ5uO2Q5a!w>$cLS5v!#_H$!|c&E!|f$C!#8'$cg01chS5w!}$,CO3O4S5xg01dKS5y!#j5%5cQ1yO3S5zO1S5{Q2T!$/_$5|Q1<!s1&}g01eRS5~!tT$!u872K!u1-6!#C4$g01fcS6!x@%!#EG%62!s4&2=O2S63Q2T!#E@%!s-&5|O5S64f3f2g01gkS65Q5z!}Q$!#l4$!v$$60O2S66Q2>O3S67Q1XQ2a!s+&2aO2S68O2S69O2f1Q65Q67Q69Q4[!sh,1WO2S6:!}U'!s4$;!vk3WO2O2S6<g01hFS6=Q1!$Cj'Ef0!sF$!#Mb$S6>!vg%f1O6Q!w_%6<Q6;Q!wH/WO3O4O6S6?Q65Q2aQ68Q4_!s2&2aQ4_Q4_O4S6@O4S6AO4!zS$hcS6B!sk%5cQ66Q64O4eO7g01ijS6C!v-%!sG%6!sY%k5S6DQ1]fq!ww$!z$1p!#<n&6EO1O1S6F!sb'!$45-!#6o$!}x+6Gf0fEQ3G!#9'$Q4a!$@D,tQ5>Q4jO1S6HO2S6I!{e%6J!zy->f0!~,$6KQ1tO2O2i2E1n!v\$Eg01lGS6L!yn&6FO2S6MO1!|Z'>Q6MO1S6NO2!#N,0\Q1OQ5`O2S6OQ!$,x'5`!$,x'5a!#N$16P!$,;%!$,c$5`!$,c+!$,]%6Q!$,]/!sh0!sF$RQ2efu!xk$!#OJ%u!#OJ1w!yf&S!tK1!#OJIllS6T!#xjT!#NW%!#OK1sO2S6UO3S6V!#Np$6WQ2~!#O++2}O3S6X!#OaM6X!so$Q2~Q6V!#O^N!$Fc+f0!tg&Y!vG&Z!#Oa&CO2S6[!#<k'6[!w,%6Y!#OqSi2F!#}H&7!s8$Fi2G!s8'!tq%Gi2H4cstr!s4$HQ1^Q!zq/!{2%\!zm&e!#5K&AQ!|F$2g01mPS6]!s5%6!{u35_Q6G!#:+%5c!uH+5cQ!{,$!s{&!#:D-qQ5dQ6FO3Q1tQ6GO4Q!}z%r!}z6q!$>#$6^O2S6_!}}%`!}}+6^!$>>+l!}}1af1fG!}}:Efr!s}&b!~/$hO1S6c!u6-6KQ6b!wP%012EQ!}h,!}9$d!}h0dO1S6e!}h26OQ6PQ6QQ!|T%v!|T/v!|T2!#6~$S6fO2S6g!|W5g01n\S6h!$6g,6ig01o=S6j!#8|&WQ1CO3S6kO1S6l!s<%!#81'!#xW%H!sh/mO2Q2jO2!$,H&S6ng01oVS6o!sM/pQ3KQ1XQ2kQ1BQ2j!#Zt/S6qg020=S6r!sZ/sQ1B!t`&2S6tQ1X!s7&2j!u{%2j!#=V%!sm'ug020dS6v!sm/wQ6k!uU&6m!$/B,S6xg021JS6y!sU/z!sU,2j!|I%!sW+{Q4_g0220S6|!sZ/}eS6~Q6}Q6hf~!}9&!v['+01@!v[0!s7%!uu$Q1V!s5/!t7'Q6o!s=,!vW&!xU'p+0!#_6&70!#7^$70!vl0Q6r!sK,Q!vV/!sd%B!sd&!$R~%71!vc0Q6v!sK,!v%,!u-%!$%=$!vb-Q6y!s>-!sT+!t7%D!t7&2!s3$!sY+4_Q6|!sF/3eQ73Q6h!s:%22O2Q!zO+2!t<%S74O1S75!vr,E!vr&22!tj&E!s`$!vr+!s5'!vr2!s=%!#;4%22O2S76!v}3F!s?&7!v}&7!sq&!v}0F!so+!tq%2S78!w0&2!tR'G!so&9!w0&9!w07!sK%Q74!w00H!t,&!w03H!sT2!t7%I!s<$!s0$!w,5!sC%S7:eQ7:!w,&IQ1f!w,/1f!w,&;O1S7<!w,,J!zy'f!tg&J!$SN%!tH&!s5'!w,2!s=%!$/a&fO2S7=!w,3K!s?&>!w,&>!sq&!w,0K!so,f!w,&?!{7'f!so&L!so&@!w,&@!w,7!sK%Q7;!w,0M!t,&!w,3M!sT2!t7%N!$\J$+01N!w,5!sC%S7AeQ7AQ6hQ1E!s=%23Q1Z!s{$!vV$25!{F05!w?&BO1S7C!t='!sa$O!sa,NO!x1$D!{['5Q3HQ7D!ss$!wR$!s3,!wP-!s;'!{U'5O2S7E!wN/!t8&P!t8,O!t8%F!sT&G!wc&G!t+&!wc+Q!sI&!{W$5!wa&H!{h'5!t&,Q!t&,P!t&%I!t&&J!wv&J!wv3Q!sI&Q7B!wt+!st&R!st,Q!st%K!tU&!x1/Q!s<'!sg+!t]+S!sg,R!sg%L!sQ&L!xB1Q!s?&S7MeQ7MQ!#L9+!$6o2!$K>$qf!s1+!s+%pQ1Af3O2S7Nf3!$K3+!s2/O4S7O!$@0Ag023AS7P!$@LW!$Hm+n!$8''S7QQ36O7S7R!$GrB!#G~\!#Gx+MO2S7SO3S7T!t]-!$j2%2S7U!#GrM7U!s|'`O2S7V!#G}$!$B~'O7S7W!uJ+!#J3liO2S7XO3S7YQ3FO3S7Z!#J3,!th'4sO3!#J>$7[!uJO[!#J>'7Y!u?+O8!$E5B!$Ip$i2I4__x3!s4$IQ!zc+2WQ3B!#DW%0O2S7\O2S7]!#F<'f1!w`$f2O!$k%&2!vs$f1!{{%^!#Ff/!#zG$S7_!#ej$7`!s>&3Q1xO!#;E&a!sq'Q7a!#>N$7_O!#w`1!$Jb-!s+$If0Q1bp+01!$l4$p,2S1!s5$fdfpO!$J,$=!t[/p+01W!t^&b!t^$!#H>+:Q7bO2O2ei2J3H!vT&Ji2K3H2!#LD$Ki2L3H2!$Js$Li2M3H2!t3%Mi2N3H2!$KY$Ni2O3H2!$Kx$Oi2P3H2!$H{$Pi2Q3H2!#Md$Qi2R3H2!$AA$Ri2S3H1!wk%Si2T3H1!tP%Ti2U3H1!tP%Ui2V3H1!tP%Vi2W3H1!tP%Wi2X3H1!tP%Xi2Y3H1!tP%Yi2Z3H1!tP%Zi2[3H1!tP%[i2\3H1!tP%\i2]2H!tO%]i2^2H!tN%^i2_2H!tM%_i2`2H!tL%`i2a2H!tK%ai2b2H!tJ%bi2c2H!tI%ci2d2H!tH%di2e2H!tG%ei2f2H!tF%fi2g1H!s1$g!s+$!#Pn5!s+$F!s+$G!s+$H!xC,6^Q!#MN0\Q6^O!#PS1_O1O2Q6]!s0%6!sd0!#PN%a!#PN8eO2!sv'!#PN-rQ5dQ6`O3!tN$aO4g023eS7cQ1]fs!#PS26bO2S7dO1O1S7e!#[H+EQ1bQ6b!$t1,7fQ1}f2!#[D;!$hw&s!{'&g!sb/hQ5>Q4e!#vg$1S7i!#P]07hO!#P]57eO2S7j!#P]-7jO1S7k!#P]@!#Yn$!#3+%w!#P]1!#`s%7l!#Z376iQ6nQ6pQ6qQ6sQ6uQ6wQ6xQ6zQ6{Q!#L{&p!#L4+!#L~-A!#L~2A!#L~&70!#Dy3A!#Lt4!#L%$BQ71!#Lg6B!#Lg:!$NC%7m!#?^%m!#DV6C!#Lg7D!#Lg9D!#Lg7E!s<$!s0$!#DV4!sC%S7neQ7n!vB&!#K\%!#LN-F!#LN2F!#LN&77!vB4!#KS%!#L9-!#K;$BQ79!#L+6!#K;&!#Ky3!#J~$S7o!vB&o!vB7H!#Ky7I!#Ky9I!#Ky7J!#Ky'J!vB5!sC%S7peQ7p!vB&!#Jq%!#Kc-K!#Kc2K!#Kc&7>!vB4!#Jh%!#KN-!#JP$BQ7@!#KA6!#JP&!#K63!#J;$S7q!vB&q!vB7M!#K67N!#K69N!#K67O!#K6'O!vB5!sC%S7reQ7rQ6h!#Ic'!#Jd'7F!#JM0F!#JM&7G!#JE1!#IA%!#J:-!#Hl$BQ7J!#Ip4!#Hl&!#Ie0!#HB%S7s!v6&s!#IN4K!#IN4!#HN&!#I71L!#I7:T!#I7+SO!y<$t!sQ&t!#I72!s?%S7ueQ7u!#AR+!s%&jQ2mg0253S7vg025_S7wQ1Ag026HS7x!s1%71!s-&RS7y!#F2'zg0280S7!#CM$jO2S7|O3S7}Q!si$Q!s?&hO2S7~!s:1gO2S80!s4'fO2S81!$TK$g028YS82O2S83!tm%Q7v!sd'!t%2iO2S84Q!sb%Q!s[%5!s[&!s/5!sm,|!s/&84!sp'!#9b%2S86!sr-7!si'!s/53!#Lp&!u,%!s$,S88!#M'=pQ1Af4O2S89f3!s;05O2f5!$qD,8:O4O4S8;!$f:_35Q37!#IA&!#K;$QO2S8<Q3FO!$oQ'8=!#LrB!#N8\8<!t4+>!#NhMPO2S8?!#LA+8@!#Ne|!s+%8<Q7UO3S8A!#L`&fO2O3S8B!te-!$W6%2S8C!uM+D!t2G8CQ7VO3S8E!v3$A!uP-F!uPw!u+%!v`+!tqH?Q7SO3S8G!tq4H!tqx!t6%C!tqH!vV&!y$/I!$xHb39!sw,S8J!#S:n!y`%K!y`'!%6T'3S8L!#S<28C!#S<,8M!wxOM!#S<'8K!#S</!s$'!#SDF!#S<$i2h4__x4!s4$hi2i4__x5!s4$iQ!#9+2UQ1Af0Q1Ef4!%+X$3S8NQ!%,D&f5O2S8O!s3&4O2S8!~,$Q!#SU/6f3O2S8R!#=X$8Sf4!#HT%Ef4Q1`O2Q8!#]2$8T!s^07!sx%U!s^&Vf6!s^+6!#Y_$8WQ8U!sa%X!#UB+7!#UB$!sT0`O2f7!sP%Y!#aV$f8O2S8Z!tx27O2S8[!x6,S8\!sB&8!#US,8]!t&'Q8]!#G:$8[O!#US4!s+;!#Uk1!s+$h!s+$i!#Uw'Y!#Uw$+01!$:u&d!#M`$!sC&!$sm&S8^fdfefofpfqfyO;!xf$=!#N@4p!#Vt$!%8</S8_!ub,!#VW-8_O2O2e!sr$J!s+$K!s+$L!s+$!$od$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!tv%!%#A$!#TAW7fQ!#Q20\Q7fO!#TA07d!#TA&!s0$6!sd0!$4d'1}O2O1S8`!#TG37kO2!s|'O;Q1z!#TG%sQ5dQ7eO3Q7fQ1}O4Q!$8s0!$5e57g!$8g,:!$7m$5sQ!$8WFt!$8W28af;!$8W18a!$8W%Q5xQ5{Q5|Q5}Q!$7E=1Efw!s~4b!#V4&f3f2Q!$6f78bO2S8c!$6f$8dQ!$6P+!s3$Q6?Q!$4V$Q!$4Q,8c!$4Q&Q!$4L$!t8,O4Q65!t3-y!$9r$8e!s:,2>!t<&fQ6!~`$gO2!sD$!s[+tQ1tO3S8h!s[-CQ2CO3S8i!s[&jO2S8k!s^&2a!u/$S8l!$8k$8mO!uf$8eQ8g!$E[&y!s:&fQ68!s:&2>O2Q6@!uV%5Q8kQ8m!s/$hQ8j!s^'t!s^&i!s^-C!s^1l!tP$!$8@$9Q4_!vR$S8nQ4_!$`F%8og029ES8p!#3Q%!$vVEx!#31%Efx!$vV2Q1jg02:MS8qg02;VS8rQ62Q!$<]4O4Q1jQ8qQ8r!$=<&sO2S8s!$=<&BO2S8t!s]?!$=W2!sQ4S8uQ1mQ8q!#Hp&S8vO3S8weQ8wg02<_S8x!uhHy!#]8$8y!s3%!$yC28zfzfz!#^g28y!{Z%S8{!#^d'8vf1f0fCQ3?O<Q26Q8!s_$<fzQ5dQ8{!#Lm%=oS8|Q1]f{f{Q5d!|`3z!|`-S8}fCO6!$zP%{Q5<!sY%8}!wV$5<f|!sh6{!}J/3Q1@!yW$@f0O2S8~!{B$@f0Q5<f}!sd6|!sd0O3!%$X$g02?>S90!sN,}!vU%91O2S92Q4\Q12Q3iO1S93Q3]Q93Q1cQ3c!s/%O2O3S94O2S95O2S96Q!%Qk'!sz+bQ1Ef~!s}&7!#;+$98O2S99O!#li$B!t[$AQ91Q!#@4%!$UX'bf0!%0$%S9:Q!sX+6!ur$!sL,!sa$!sM&;O!u,%:Q9!s6$<g02@KS9=Q91g02AcS9>Q91!#b:=p!$,?+9?!#AE$!s9$!#bC-7!#>^1S9@!$=IF!#FrW7TQ2~g02BoS9!#p/$!#Eu$OO2S9BQ12Q1R!%OF%3!%APE!%7o,!$gFU!#OV%!#rM'!u1BYQ39Q!u+%9BQ1:O3S9C!#s0M!u_$DQ!$>F$MO2Q1TO!#~R%f1!#8;%!wW%_!s>%7_Q!$Sc$!#C+4f0p+01EfdfeO!#m7$=!#?EF!|E$6!zV2Q9<!%7Y&9;O3e!sE695!sE496!s5&4Wg02CRS9DQ92g02D>S9E!|b$:Q94O3S9FO3S9Gg02DiS9HQ92Q94!tV-9GQ9;Q1;e!$h]&p+0!#b7$B!$]w<!$^'1Q!$_m%pQ1;fjO2S9I!s8/pO2S9J!$]u1ff!$sh&9KO4S9L!s=&tO2S9M!$^P>{!}U%N!sd&O!$`y/97O2S9P!$|P3!%63$!sW$Q!$a2,vO2S9R!$_l=fh!s^+SQ!%%`4e!sD+T!sz+rO2S9!$aT'!%%G&lO2S9V!sf3b!sf+WO4O4S9X!%%JIi!s_+Y!s8&oO2S9Z!vQ9|!vQ%[!sY&\!tz+sO2S9]!t19g!t1+^!s8&mO2S9_!sN3c!sN+`!vx-uO2S9a!u9>!ti&~!{B$!sf%b!s@0!$gX$!%%F,qO2S9c!ss?}!u^%d!sv&e!s_&kO2S9f!sY,5!yR'g!#A@%9h!$dk&!$l4'f2!$p9A!%69:!$p#-!s2'!#;>$iO1O1S9jO1S9kO1!s$1S9l!s95m!$p,%9m!#;g$ng02F8S9oQ9D!$o]5!si$!$ox8!t?$2O3Q9!uf$p!$ob%!we59LQ!}5+!|j+99O2Q!|G&9RQ!zd'!vU+!#4\%!%+{,!$p&/9q!vt5!%+{$!$o@'9nO2S9!|I$sQ!$oC-5;O2Q9r!$oC29n!$oC&S9t!$oF8!u[$O4O2S9uO!$oF,!sa$9u!sa$vQ!%+8&Q!%+3I9gQ9f!#54$9cQ9^O4S9wQ!{P+9\Q4PQ9T!{p-wO2S9!%&S09YQ3zQ9KO4Q!}4,}Q9_Q!|R%S9y!~fD!#6b%S9zQ9JQ9eO4!x#-S!tJ&!vt${!x%-!sq8!|Q-p+01@!}I-|Q9N!}:%!#5%'9bQ9VQ!#4_$O4S9}!xs&!xT-3!%++-pB012CQ4WQ9DQ9PQ9FO3Q99f0O5Q4_!#Dn'FdS9~Q99Q3WO2S:0Q!#D04!#WY,@!#X9,:1!%hr%S:2!#D8&S:3!%GJ0EQ98!#CU%!t/%4!sX%5Q!sP8!sw'6Q:3!#DR%:6!y\%!s1$Q:6O3eQ:5g02H0S:7Q1dQ98!#<G$!sn'!#Dl%9O2Q!t='8Q4^Q98!s6%!#<r&:8!su&!s5&0!s5&!%/M$!v1%3S:9g02IIS::!vD'!sg,9Q:6!#=[2Bp+01C!{%7!zn1!xl-Q:1O2S:!}%$!{%%9xQ!zJ'!xW@!#5{<!%##:!#6;92@O1S:<!#5\,:=!#5o3:>!s95?!#6&%:?O2O3S:@g02JWS:AQ!%E1$!#5g1!si$!#6&8!t?$!%ED/:<O1S:B!sI&:BO2O3O4S:C!#6E<!w&7:2!vwA!#6E2!#6H$9O1S:D!ua+2S:E!|w7!#6M/:@O2S:FO!$~g09qO2Q:F!#6J2:@!$~g@!u]$O4O2S:G!#6G-!s^$:G!su$!#6DRWQ9V!#6D%UQ9SO4S:H!#4N+9eQ4PQ9K!#6D,xO2S:I!sk1zQ3zQ9^!#5P-3}Q!#5F'S:J!#6DD!#7r$S:KQ9cQ9bO4!w~-YQ9Z!wv-!sg8!#6:1A!#6:+:LQ9[!#6:%!#83&9|!#83+O4S:M!xh&!xA-4!#6:83fQ:;!~g$Q:2!#6:&4`!%2{$!#Pd$!%9a4tO2S:NQ4jO4S:OQ4lQ4m!#QK%tQ1WQ1t!%8q%PQ!%8f49?Q!#QBI!#OdV6VQ!$fK-!sSBW!sS$W!#OV'!%7XJ6YQ6Y!#f;%ZQ6Z!#O6%!%7CNQ!%7>&!w'&O2O6Q!%7<&!w?'!%7?$!w%$O3!#7'-Cp+01D!yQ6!{U2!#7'-!#;--A!#ka1O2S:PO2!|&':IQ!{K':MO4S:Q!ye<!%7XNG!#7W6!#7o,!%[~$S:R!#7#-S!#7:2!s$3S:T!#7J&T!#7J$UQ52Q!%7K'!%7C-!st$!#7E9R!sA-kQ1s!%7C&s!s{%VO4S:W!#7@%!v/&!#Ew4!#6P0X!vN'Q5<f4!%%x&!$si$!$+G$:YO1S:ZQ5AQ:PO1O3S:[!%6g,:\!#6~0UO2S:]!#6~1:EO2Q:]!#6~3U!#6~AW!#6~'^!#6~/UO1Q:^O3dQ!%6b04Q!%6]4:VO3O3S:_Q4jQ!%6X-:PO2O2Q:[!%6X%!%6H,Q!%6CC9`Q9_!#7n%]Q9Y!#6#-!#O50!{<0B!{<6`O2Q9^!#8@,y!#Ts+!|@%KQ3zQ9S!#7I-3}!#7I+!#8:D!#9h,|!#G5-!#Gi%!|a+!sd8!#871B!#87'Q9d!#84%!#9{&:L!#9{+O!%6V0:EQ5OO3S:a!%6K2pB!%6F,:\O2S:bQ!%6A$!${j0z!$pk/:c!%-d%zO1Q:_Q:Pf?!%-W7z!|D$2Q5TQ5UQ:_Q1tQ:Y!%61%:_!wl,5V!|Y%2Q:NQ!%5y':V!%5y-sO2O6S:dQ!%5t'sQ1s!%5t,s!%5t&Q5ZQ:bO1O;Q5[!#60%C!%5m$!t|$Q!%5h$!#4g&!v5-O1Q5!#6B$!sP$NQ4jQ:d!%5f'Q!%5a$!v:$:cf?!%5a/tO!#va&!$uo':!%0u&!#`d$Q!%5D$5!~J,1CO2S:eO1S:fQ1uQ:`O1S:gfGQ4_Q!%5?$5!wO0{!wO1h!wO&{O1Q5hQ:gO1f@!wQ8{!#3X$!%5:0Q5jQ!sj$O2Q:!%553{!u3%!%5505Q:fQ5k!t9$O3O2Q!%5'$6!tt0|!tt1j!tt&|!%5'-!}R/C!}R4O1S:kfA!uA8|!uA%l!uA5j!uA&l!uA3|!wN&!%5E06Q:Z!uB$!tv$!w}$p!sk%Q:kO3!#{F%t!#zf@!u<,D!u<6!v_$!%5I1:eO2S:mQ5t!t'NE!t'<S:n!%5W0:eQ:n!#{~'v!|&$!%1e,!$Cd&Q:e!%1'+!s;$3O4S:oQ!%5H':e!#yw$:pO1S:q!#|l+:e!u#EH!u#>!$x|%61Q8sQ!#vt4!%52$:s!#}E&:p!#}E/:eQ:rO2S:t!#{R$:u!#}E,!s3$!%4o+:!&4p%:v!}$'!s4$w!v03!%4o$:xQ!%4j'6>!uv%!%4W,:xQ:w!vR0!%4W&:y!#~]2:eQ:tQ:s!#~]'!u+$!sB&s!%%&'<!vj$!va:I!#t#$:z!#:T0!}N$S:!$zg%:s!&B#5:zO!&A4/S:}f0fM!$X#9y!%+1$:~!zY%;0!y_,!%4=';1Q1yO!$Wj5:|O2S;2!$Wj-;2O1S;3!$Wj?p!$MS$!$Wm'!s6$!$Wp0p+01P!$V#/!$JD%!#J>F!$;WWu!$;-+6V!$:{$;4O!$:{L;4!$:{'!%[l'!%2QL4wQ1EQ6Y!#8d$;5!#9F';5!vG%4vO!#JjR!s+$!$313!xP/!xi$;6!xL&!$3+,!y~$2Q6]!s0%!%1o-y!#:~&!%Y2$2!yN$!sy,!xi$!sv&!#6n-<Q:fQ:|O3Q1yQ:}!{k+=!{k?J!{k%;7!{k0;8!{k$;9!{k+;7!{k'lp+01E!{e0;:!%2,>p!$Vd$!t5$;!$cX$!uG';1Q;;!{]7;9O2S;<!{]0<O1S;=!{]DO!{]2O!{]5Q!{]=!$`OLW!$]z%!$`O,XQ!$`O1X!t7&!tF&!s5'!$Yy1!s=%!%-O5!%:6%;!$~I%;>!u-0!$Z-%!sK%!$`f5Z!sd&?!w2&?!$Z-6!sK%!$`f2!%;6%!$Z-3[!sT2!t7%\!t7&@!s3$!$Z14!sF'AeQ;A!v\&\!$`i4]Q!$`i1]!$`i&!t5%!s5'!v\2]!$`s4!sV%^!$^l$;B!v\&B!$a$6^!$a$:_!sd&C!v\&C!v\7_!$a$7`!$a$9`!$a$7a!$a$'a!vY5!sC%S;DeQ;D!vY&a!$a$4bQ!$a$1b!$a$&!t2%!s5'!vY2b!$a24!sV%c!$Gq$;E!vY&E!$a?6c!$a?:d!sd&F!vY&F!vY7d!$a?7e!$a?9e!$a?7f!$a?'f!vY5!sC%S;GeQ;G!%,O+f!$^f+!&\~$!$aS0!sK%g!sK,!un$S;HQ!$aj-;H!$aj&1V!s3,!$ar-!s;&Q!%,-7h!t,,g!t,%!%+&%;!$b<%;!$b<4;!$b<8!sw%i!sw,h!sw%!$bS%;L!wJ&L!$bS3;!$bS5!st%j!st,!%N`$;M!$bj6!s<'!$bj4k!sg,j!sg%N!sQ%;!%2?1Q!s?&S;OeQ;O!sk$!s%%!#?a1!%+=CQ!%'<D!%%:a!%$k76U!$TU&;P!#@XNP!%$k^!$TM$!vK,7]Q!%$#'!%#j-s!wy%2S;QO!#@{'!#;B$!%#jO2!$;o$p,!%#j$20f!%;G$!%#m:!&a5%;R!%#m$!#>'&:vQ;RO!$P<~!$P<~!$P<V;7!#@}16Q;7O!#D60;8!#D6&!s0$6!sd0!#D6$;:!#D68=O2!sv'!#D6-=Q:fQ;9O3Q;7Q;:O4Q!$}R$>!#D68;;!$U=,;SO2S;T!#D+$U!#D++S!$}R$G!$}R@p!$r}$!$V80;V!$S9$!#Cz-VO!#Cz6UO2S;W!#Cz/WO1S;X!#CzCP!#Cz1P!#Cz4R!#CzfX!#Cz4Y!#Cz2Y!#Cz&;!$vk4Y!#Cp4;?O2S;YQ1BQ;?!#Cf6Z!#Cf:!#Bk$S;Z!vv&Z!#<U6[!#Cf7\!#Cf9\!#Cf7!$]P$!s0$!#<U4!sC%S;[eQ;[!vE&]!#Cc4^!#Cc2^!#Cc&;B!vE4^!#CY4!#Bf$BQ;C!#CL6_!#CL:!#BQ$S;\!vB&\!vB7`!#CL7a!#CL9a!#CL7b!#CL'b!vB5!sC%S;]eQ;]!vB&b!#CL4c!#CL2c!#CL&;E!vB4c!#CB4!#BO$BQ;F!#C56d!#C5:!#B:$S;^!vB&^!vB7e!#C57f!#C59f!#C57g!#C5'g!vB5!sC%S;_eQ;_Q6h!#Ax+!#By&;I!#Bb0I!#Bb&;J!#BZ1I!#BZ4!#A?$BQ;L!#B84K!#B87!#@m%S;`!v6&`!#Ay4M!#Ay4!#@y&!#Ab1N!#Ab:l!#Ab+kO!y<$a!#Ab%!#J,1Q!s?&S;beQ;b!#>=+!s%%!$y[,!$xpD!$x,D!$v\D!$tTD!$s'D!$qhD!$q;a!$pj7!#C;,c!#C;Nc!$pjl!s+$h!s+$!$pZ38NQ8QQ8TQ8XQ8YQ!$n9'!$mx-!#Ca+dO!#Ca'd!#7d$!$mxr2!$XO$!s0$!#er%!$mx+21!#>-+f|f}p+01!%4e$p+01Jp+01R!$n%?20!#>o3e!$n%,!#Dk-eO!#Dk~!#Dk~!#DkWS!#An16Q;SO!#Dk1T!#Dk'T!#Dk1SQ8`!#Da4XO2!sl'!$mq->Q:fQ;UO3!#Cp$!#qQF;VO!$mq3!#q+RM!#o'<;f!$n+0:eQ;f!#q+&:oQ!#p>RP!t9>g!#Ff&!#ox<;gO2S;h!#ox$;i!#ox,!s3$Q!#n`7;h!#n`1!t8,O4Q8oQ!$k,Mp!#c=$!u:$!s3&!$k328vO3S;jeQ;jQ!$i@H!}T$!#Nk%k!s6+!$iF2;lp+01SfE!#J^9k!vt3S;m!#JX'!$iY%G!$iY'!st&Q5<fE!z4$m!u3%|!$5u%TfF!#{J%!x68S!x68S;nfG!$im&!sl$Q5<!so%;n!$ip&G!s~?T!y693Q1@Q!$iy0H!sm?U!sm:O3g02KCQ1]f1!sW0V!#5T3oQ1}Q1CQ1|Q5=Q;oO1S;pf:Q2ZQ1?g02LN!$y5$g02LlQ1C!#~g%!&N~0p!#Ks+!#M''X!#M'$;Y!#8Q-!&oTm!'#3&!&oLBC!&uED!$k|%;o!zf$UQ1;!$'[&bQ7!%O{-;qO1Q5=f0O!&%v$!$l-+;p!|9$!sj$CO2g02MLS;r!vo$O6O!#Ep$<Q2nQ1>O1S;sO1S;tg02MmS;u!wo%;p!%=^'4Q3pQ;sQ1}O2S;v!$oL,O2S;w!#5k&qO2S;xg02P?S;yQ3k!$:1&C!$:1&CO2O3S;zO2S;{O2S;|Q!$R5%<!&g`$;}Q1<Q;sQ;}Q!tW%3f0!tV11;Q4XQ1=Q1:g02PgS;~!s1%QPS<0Q1=g02QnS<1!v6$4O3S<2O2S<3Q2Ui2j2bsn10112D00021112j00!s~%g02RnQ1|O1S<4O2S<5!vu&BS<6!$Rs2;qQ;{O2O2Q!sB&AQ;q!wx&!u<6!s_%f0O2S<7!uG-!te$!t_6!tJ+!t'$;tQ;vQ;t!t'2f0!sf@i2k1o!sk$k!u4&<4!w6&;}Q4P!t3,BQ2ZQ;}Q<5O2!v|+Q!vw$Q!vr$Q<1Q1}!vn%g02T3!vE$O6!uU&2Q;x!uK,f0O6!vA&1CO2Q;rQ;q!#=8$!v\'!$<Z$;xO2!vd&S<8Q4^!vt+6!ve92Q<8!v[Je!sh;;|!shL!$:B$;x!$>u+;zO3S<9O3S<:Q5WQ;xQ3k!s<$!u%'g02UF!tz&:!t8'Q;sQ<!#[:$jS<;O5S<<!tt0!s5$Q;}eO3!$L4/ZO!$L438_O2!u8,S<=!$L6+ZQ!%3p+Q8_!tL+!s9&f!$:,'!#E8'!&^:3p!#Yk+!#6:'Z!#\?-;@!#\571!#i07!%I$-!#6S$O4!$M=_8K!#KH/!#LnF8L!$%dI!#Ki$!u@'!#SB$Ef0f1O2S<>Q<>!v2&EQ<>!va,S<?Q<?!#K;%!'4:,!%9@/]!#;/+O!'0nA!$Mx1ZO!$Mx4Z!$Mx'!xk$!$Mx0[p+01\!$C~<!$CL5fz!$CA&!s5$p+01EO2S<@!s;2KO2S<A!sc2p!$U<$!$U:$<BO4S<C!s@,OO2S<D!$DjAV!~_%E!sj&F!$GN28^!#;6$<GO2S<HO!$t{3~!tN+I!$GW+p!%wu$S<J!uq>p+01C!sd+K!$u%4p!$g#$!sG&L!t'/MO2S<!$Y_,!s?+!tu$N!ts3|!sl+OO4O4S<P!$u2Hp+01D!sb+Q!s;,JO2S<R!vt<!$9,$<S!s_&T!u1/NO2S<U!t=<B!t=+V!s;,HO2S<W!uL3}!sQ+X!wA1PO2S<Y!uN>!tx,YO2S<ZO2S<!$w8%<\!sI3UO2!$uS/p+01LO2S<]!t&BXO2S<^O2S<!$NV$S<`!sh,FO2S<a!uI3{!uI+b!$]-%<c!$]-&X!$VGN!$fQ7!s%+QO1S<dO1S<eO1S<fO1S<gO1O1S<h!s,%!&oC%!s$,S<j!$V0%<jO2O3S<kg02VYg02WEQ3>!$Ut5!sk$!sQ$l!sD322!s?%mQ;zO5S<n!$f<;<CQ!}{+<FQ<5Q!|w&<JQ!{,'<cO4S<o!&fz=GQ58O1S<pO1S<q!uJ,rO2S<s!$a#6S<t!$VE/<kO2S<!$tl&!$VE'XO2Q<u!$VE2<k!$VE@!uf$O4O2S<vO!$VE,!s^$<vO3dg02X1!$VG6<HQ!#>B$w!#<Q'<!#B;&!$V13g02YGS<x!wW$;Q<lf0!{|7!w5/bQ<a!#6z$<]Q<VO4S<yQ!|[+<T!{K/!#Mg/Z!#N@42Q<L!}P1RO2S<z!t@1QQ3zQ<BO4Q!~u,}Q<WQ!~5%S<{!#4[C!#8}%S<|Q<AQ<`O4!yK-K!tM,IO2S<}!yX-!st8!}}2!~|$~O2S=0!t4%=1Q<E!~o%!#7&'<\Q<NQ!#6]$O4S=2O4S=3O5!$Vn-X!$Vn$=4!$Vn,5!$Vn3<tO2S=5f1Q5ZQ=5!&cN$2Z7!#<o%[O1Q1=Q<wQ1>!$T_%!xN-!#Gg'f0O3Q!tO+!tA/O1i2l1v!tB$l!$U,%[Q<wQ<H!yh+!$W0$<w!xU,<G!#c}$=6O2S=7!sS$!sK4!#H$$<HO!#dR$O2Q=7Q5WQ<H!#F$&Q4^!sq'O6!$Js&!w2&O1S=8Q=6Q<GQ;rQ<GO1O6O6!#IH$>Q4_!u%%O6!#?W3!~Y&!~#7!$eA?!s5'!#5K$!#5H3=9!#5H%=9O2O3S=:g02[Mg02\9Q<m!$tB&C!#5H&CO!':S+9iO1S=;Q1WQ3cQ!s/$!sj%<O4S==!#5E%!u/&3=!#Oh$\kS=>!va$4!vs'!w:$?O3S=@!#516GQ<pO1S=!'i;+=BO2S=C!sS4GQ!#5N,=DO2n010!s#$20000S=!$o]7!#5Y/=:O2S=!$tx2<sO2Q=!$tx3=:!#5Y@!uz$O4O2S=!$tx/!s^$=G!#5Y$]XS=HQ!$tz@!#4M1<5!#3{&<zQ!#3A&!}E%Ip!'E105!$r=-i2m1y!yx$m!wV%Q!wQ'g02^gS=JO3!#7%&sQ4X!xB$:Q=<!#]|$!s?'5OO3!vx-101Q=Eg02_LQ=@Q<rQ=BQ=DQ20Q=;Q=!&pp$AQ=BO2!s1'DO2O9O4!%&n-`_S=KQ<^Q!#X$/!'|D02!%1\'S=LO1S=M!#XG%=M!z7%NO2S=OO2S=PQ1!%'V1g02alS=Qp+01Y!sX%2S=RO!%HZ/p!#]q$!%H\0=Qf0!sW$S=SO2S=TQ!s]+!%H_0!t'%X!t'+U!%Ha'<^O2S=VQ9=!sH%9>!s-%!$,P@]!#P71]!$,P4_!$'\/!#PA3!%H_S!#PC936!#Oq@35Q39!%Hn&Z!&?]'O7S=W!%HDB!t&I!%Gd/!#Pw@S=!x1%XQ7\Q1Bf0!ta%2S=YQ1XQ3AQ1Bf1!%GU2!s_$Z!%GR$_f}!#PVB!s+$!%GP<=QQ=V!xw&Q=U!%GP2!sE$g02bJS=[!s7$!zt$\!sU4=P!s5&4Wg02c0S=]Q<^!#Y#+=NO3S=^O3S=_g02c\S=`Q<^!{{$N!#Y+&1;Q=_Q=U!%1%2\!y{%!#3;$Q=C!#3<4!%06<!#HK7!$wo1!s/'!}c%!'N$'S=bO!#9~3c!s95d!#:9&d!~<%eQ3eQ=]!#HT5!sd$!%/i/<dO1S=f!sI-b!sI&=NO4S=g!#H[<!#D96=R!#Co+!#6r1!$x?9!#:M+O2S=h!#776!#9o0eO2S=i!#9o1=CO2Q=i!#9o3e!#9oAg!#9o'j!#9o/eO1Q=j!%/iV<OQ<!%E^$Q<MQ<KO4S=k!#E5+<`Q4PQ<B!#G10SO2S=l!sn1|Q3zQ<V!#F=-3}Q!#F0'S=m!#G1D!#I4$S=nQ<]Q<\O4S=o!w|-QQ<R!wt-!sj8!#G#1[O2S=pO2S=!'E9%=rQ<S!#G#%!t['=1!#I%,=sO4S=t!xo&!xP-6!%/x8=]Q<ZQ!}a%uQ=R!%?7/Q;wQ=J!#;B24|O1S=v!#;'&v!{m%wO2S=xO2Q!#;$2!sH$S=y!#jt'=z!t+&=?!sS+Q;wf0Q!sf$!sP,!#kC21C!sH$O2Q=z!#;$%=yO2!#G+2=?O2S={!sR&S=|Q4^!sb+!#4$'|!t7$!#5#&;wQ=?!tN,eQ=Jg02dkS=}O6!%3@%=J!#57,wO3O3S=~Q4]Q=J!v#$w!#5/-~Q=y!#5/2!s'$^!xg6!zq2!#ON-!#=S$Z!#=S&>0O2S>1!{9'=lQ=mO4S>2!~V$!xe?!#62B!#Hi3!s%84|!#5a,>3!#5t3>4!s955!#6/%>5!y@$>6Q3e!%?5+1FQ3jO1S>7!#5l+>4!#670C!sA-3!#6/&wO4S>8!#6//!u}%!vx0!}71!#65%yO2S>9!}B-=sO4!%>}<!v9'57O1S>:O1S>;O1S>!%B>+2S>=!|x7!#6J/>6O2S>>!#6J2hO2Q>>!#6J2>6!#6J@!up$O4O2S>?!#6J-!s^$>?!#6JWXQ<W!#6J%UQ<Q!#4U-!#`&0!zT&[!#EU$>@O2S>AO2S>BQ<VO4O4S>!#g4,TO2S>!#g40=nQ3z!#7U$>E!wh,3}!#5y+O4S>F!#6pB!%W%%>GQ<MQ=1O4S>H!|Y-|!#8L,!#8?1!sj+!#6p1\O2S>IO2S>J!t&&KQ<_!#6p%!u;'=r!#8h,>L!yR+!xs-7!#6m5!~s$!#6_0=KQ<Z!#BE$>!wu%!#69%>0!#Iy4!+1x';Q=T!sH,!#Id&=R!#IO+ZO2S>N!#IO%Y!#IO%Y!#IOA_!#IO1_!#IO4a!#IO<=XQ!#F#&`f~!#F#d>N!#F#'R!#F#5>NQ!#Eo&!sE->M!s5&=uQ=`Q<Z!#EI4uQ=R!#7@2^!uu%!xL%!z55!yk2>9!yk->LO4S>O!xp>!#F+E3!#Ex3!#X~0=aO1S>PO1S>!+N2$>R!#6f4!%>y3S>!%>i&>!%>i$>U!#F&/1F!#X{$>V!#6^,S!#F2213!#7G%WO1S>X!sQ-R!#F:->Y!#F:5>CQ!~X+!~G2>1!~G+Q2UQ!v`+!#F24!#6f0Z!|q7!#6f0UO2S>[!#6f1>=O2Q>[!#6f3!%>uA!uM$!#6f$\!#6f/UO1Q>\!#6fWIQ<}!#6f%DQ<|O4S>]!#4N+=1!#6i5\!#6i%^O2S>_O2S>`Q<K!#4-$a!#6i+!up$b!wI1GQ3zQ<QO4S>c!#eO,}!#5r+!#FXD!#8e$S>dQ<UQ=r!#8h-=n!{v$V!sm$>D!sg9!#6c1]O2S>!%ld'>fQ<!%OI%!y7+>K!#8X0g!|n'!xm,8!#FO<~Q=^O3Q>0!%^]2f6S>hQ>A!#>A%iQ!#F'323Q>^!#FS$2S>j!#7'0Q>@!#Y|223f0!sU&Q!sU+!#Yv023Q>@!sy+k!#7K'!#;y$lQ9=Q>@g02gBS>m!#<F&!#7QA`!#7Q1`!#7Q4b!#Yz=!$:YA!%z#\!#Yb$!zj%n!$'5G>n!#Y>1!$;R<!$W?&=MO2Q1BQ=M!#X|%!++01>o!#9fA3!#9f323Q>l!x6+k!#9f2!sE%!#J}%yO2!sM4>i!s5%g02hSS>p!#`h$i=S>q!z,&4S>rg02iiS>s!z@'!tS+>rQ>k!#:32_!xW%!~'0aQ!~=+!~+2>B!~+&S>t!#6Q%!|C?!#:3<!#:,4!#G+0!s>+<fO1S>u!#9b&v!#9u4w!s95x!#:0&!'a;$>yg02k5S>zQ>q!#Y95!si$!%Qx8!t?$!sA,!#J^-<e!#{E%>{O4S>|!#YL;!#6v7>jO2!#6[%Q>bQ!vm4!#J@5GQ!#J0$!'eP+2S>~!#4Y6!#:H0yO2S?0!#:H2ZO2Q?0!#:H3y!#:HA|!#:H&?1!#:H/yO1Q?1!#:HWLQ<R!#:H%YQ=nO4S?2!#83+=rQ4PQ<!%~I,p!$1N$S?3!w,1dQ3zQ<|!#XG/}Q>`!#JM&?!#9zE!#;y$S?5Q<DQ>KO4S?6!x+,>GQ>9!w|-!sj8!#9}1^O2S?7!#9}&?8Q=0!#9}%!|f'>fQ<A!|f'?9O4S?:!|c'!xM,9!#:$5!~a$Q>qQ>_!~\$Q>j!#YQE!}3/3j!|@$?;!s,%<O1S?=!#Yk%?=!{E$?>O2S??!#Yk6?=O2S?@!#Yk'?A!#Yk:!sf$!sP,!#Yk5??O2O2Q?!%L'$;Q?@!#Yk-={!sG&S?B!#Y`%!s6$!#52&?B!t+$!#Y`0!tC+eQ=JQ!#Y[9?>O3O3S?C!#Y[+!s9$!t$+CQ?@!#642`!#Km$!xn5!zx2!#BB-23!#BE%]!#:Y$?D!#8Y%O2!{E'?3Q?!xs$EQ2UQ!xt@!#Y`h?!%qt-?!+]}3S?G!s95H!#6[%?H!y5%I!#Y`/!#5x-!sd$!#YX8!t:$2O3Q?>O4S?J!#6;/!uu%!vu0!};1!vu%?@O2S?K!}F-?9O!+-s<!#66/?L!|g7!#66/?IO2S?M!#662~O2Q?M!#662?I!#66@!uX$!#66$N!#66-!s^$?N!#66WBQ<A!#66%JQ>G!#4A->K!z99^!z9&O!z9-|!#6X0WO2S?P!wD15Q3zQ=n!#X//}!t00?DO2S?Q!#:r'O4S?R!#6kB!#8D$S?SQ<YQ>fO4S?T!#O1,d!#8G,!#8:1!sj+!#6k1_!uI$!s|%UQ=q!#6h%!#8]&?8!$4d&O4S?V!yC+!x|-:!#6e5!~a$!#6W0>hQ>_!z@&WQ!#IW6?D!#6?$2S?X!#IW2^!#IW7!sU%Q!sU+!#IW4^!sy+Y!#IW+_O2S?ZQ9=Q>^Q!#IR$\!#IRDb!#IR1b!#IR4d!#IR6!#FuX?Z!uT+Y!#Fu5?Z!uC&?@!zT&!sM/?W!s5&!#;5-?@O4S?[Q>s!wO'!#7X+[Q?Y!#7X2a!uk%!xv&!zY4!z72?K!#79-!y?A!#FcB!#70:!#<t&!#F['?\!#6k4]!s95^!#6~&^!#6~$_Q!#FV-!#6~/]!#F;0!#Yx,!t:$2O3Q>{O4S?`!#6~0!v=C!#6~%X!#:X0VO!#iU@GQ>:O1S?aO1S?!#{M+2S?c!}57!#730!{L$d!#731?LO2Q?d!#733_!#73A`!#73'e!#73/_O1Q?e!#73WVQ<]!#73%zQ>d!#4a->f!#738_!#73%f!#73+=n!#730XO2S?g!wQ1SQ3z!#8=%!#y;,!#73/O!#?;,O4S?h!#70B!#9>$S?iQ<JQ?8O4S?j!#9D+?5Q4P!#8w&!#8j1!sj+!#701`!#70,kQ>J!#70$!#95'?U!#|9'?lO4S?m!|r,!x|,;!#Fr>?Q!~c$Q?X!#Yw2kaQ=pQ4\Q3g!#?a&W!{a'!$<U$?nO2S?oO2S?!u,%U!$5D0loS?qQ3^g02mVS?rp!%6B'O2S?sO2S?t!#jY4[!#7}2!sj$Q?rf!'\`&O2Q!s_+!#8,0!sQ'p!%8&'!t:%u!#87'=pO2S?v!#k5%[!#k5%[!#86Ac!#861c!#864e!#k5Gbp!$YD$!#XS-!#8YA!#k84!u\'Q?v!v0-u!#8a2!sM/?o!sM6?p!s5&4XQ3^!wz%n6S?wg02n^S?xg02oJS?yQ=pO1Q9E!xy$^Q?nO3S?z!#Ih${g0302Q=pQ?n!#95-{Q?u!#952!ut$!&KW&!|^5!|<2!~M2?O!#;D%!#BM'S?|Q?PQ!{\B!#9P6!#9M4!s+2!s>/!'l$$?}O1S?!+<Q3S@0!s951!#9S%@!#X%$@2g031@S@3Q?x!#kt+2@O1S@!&+2,!sq$!#9`+!sA/?!+<j&?nO4S@5!#9`0!vh-!v1%!vt0k!#9`&t!$YX&=lQ?lO4!#9`;GQ!#9P/@6!#3R6!#9P/@2O2S@7!#9P2cO2Q@7!#9P2@2!#9P@!uU$O4O2S@8!#9P-!s^$@8!#9PWKQ<M!#9P$=lQ?5!#7%-?8!#9P8`!#9P$@9!#9P+>G!#9P0YO2S@:!w51iQ3!#:Z%!#X&+!#9P1f!{'-O4S@;!#9PB!#;[$S@<Q<zQ?U!#;^-?S!|74f!|7,!#;Q$S@=Q!#;G1!t&+!#9h1!%~j$!t<%>Q4P!yG%!#;j'?k!$#W&S@?!yX-!y9-<!#l[6!#3g%Q?wQ?xQ?yQ>IO1Q!#3J$Q?t!#9r131lS@@Q?tQ>eO2S@!$Qu$!#9T0337S@BQ1V!#8C/]!#9U&@C!#Ap3!s%~!s%T!,<s$O1S@D!#3E2!s$uS@E!%E/$^!v9%F!#M`11VQ?s!%3B$!#<i1@Bf0!#Js&7!yi&!se+6!#=J+]!s_5Q1VQ@!+&x$f0!s_3!#=J-!x3&sQ!tt']!tt%G!#N[+!xs$H!#=J%]!#=J%]!#=JAd!#=J1d!#=J4f!#=JGdp!$mZ$!#=JS!vW&tO2S@Ig033TS@JQ?s!${p$!vL1@IQ@H!vE%GO3S@KeQ@K!#=?&@A!s<$!$HR$34jS@L!|'&3S@Mg035VS@N!|>'!t'+@MQ@G!#<r2c!v:%!~,%!#4$-!#3&4@>!#3a/@CO2S@O!#9;&>DQ!~aD!#O<E!#<d1G!#<|3p!{,,P!{@5Q!s95R!#<l&R!#<l$SQ:AQ@L!#<D5!sd$!#<_8!t:$!$&;0oO1S@!$',$gQ@TO!&R2$@U!#<z/!vpJ@F!ve;!#<z2!#<}$aO1S@V!u\+2S@W!#6o6!#=&0SO2S@X!#=&1@6O2Q@X!#=&3S!#=&AU!#=&'Y!#=&/SO1Q@Y!#=&WQQ<U!#=&$>DQ?SO4!vM,?U!#=&8a!#=&%Z!#=&,d!#;%$[!#=,+ZO2S@!${i0@<Q3zQ?5O4S@]!#^G,!#=00@9!#;|,O4S@^!#=0B!#?;$S@_Q=lQ?k!#?>/i!u:3@9!#=0+!#?1$S@`Q!#?#1!t&+!#=01b!#=0,a!#=0+!#?J&@>!$,y'@b!}M/!y?,=!$&e8@LQ@OQ?7O3Q@F!#<x26cQ?rQ;yQ12Q2AO1S@cQ3]Q@c!za$7O1S@dQ3cQ@cQ@!$S+$@eO2Q>7O2S@fO1S@gQ!#=S2!|n$DO1S@hO2S@i!#:,'!#8e$@!$Q:%!w\,fO2Q@i!#L#+@g!s5&!#L#+37o!~R$cQ3kQ@eQ1{Q!%9F&5O3S@jg038WQ@e!#6{,@jQ@i!#5v2dp+01e!vs'!xn-!wp5@a!yS1!#?t3^!#9V%!#:y'_!xk&!x%'!wp%S@k!ws>!#6B3G!#6#8!,#M&S@!&p#4@!&p#&@!&p#$@ng039c!#]i5@!&oy&@eO2S@o!#|~5@[Q!|k+!|Z8@iO2S@p!|U+Q2UQ!uY+!#562GQ!#5-0q!zm7!#5-0nO2S@r!#5-2WO2Q@!&o^3@n!#5-Ao!#5-'s!#5-/nO1Q@s!#5-W|Q<D!#5-%bQ?iO4!yO,!#NK'!#5-1b!#5-%t!$SI$@uO2S@vO2Q?5!y8%w!#54+[O2S@!&_D0@_Q3zQ?SO4S@y!#Og,}Q4P!#3p%!#}LD!#72$S@zQ>DQ@>!#75-@<!#4y3Z!#4y,d!t,$@!%3[7!#4v3c!#4v,{!|OB_!|O3`!|O/!z8+@a!$%'&!vK%|!|]'!yc,>!#5R5!~^$!#5G2:OQ@i!#~'5>QO1S@}O1S@~!|=$kQ@~!|[$A0O2SA1O2SA!#}t51!#~i0!s%%>P!}M$A3O1SA!$SN'SA5O2SA6!#5f1A6!#5f1!v@%!$XS'@iO2QA1!v8&A!&p#,A!s5'!#N>-3fQ?yQ@iO1!#}U%3^QA0!%R+%A7g03;]Q@iQA0!#Dy,A7QA!&p?3ep+01f!zG1wQ!zY+!zH2@p!zH0!wk@!#ZRB!s85!s>7@!+p+-A8O!#5l2A9!s95:!#6#%A:!xJ%;g03<k!#6#5!sc$!#m,8!t9$2O3!vu$SA<!#6B6!vF=!{x%A6O2SA=!vQ9!#DR5!u|13OO1SA>O1SA?O1SA@O1SAAO1SAB!uc+2SAC!|,7!#6j/A;O2SA!+og2@qO2QA!+og3A;!#6j@!v$$O4O2SA!+og/!s^$AE!#6jV=nQ<Y!#6j$?3Q@<O4SAF!#:=,>!#6m8c!#6m$AG!#6m$AHO2SAIO2Q?SO4O4SAJ!#6m+\O2SAK!x+1zQ3zQ?iO4SAL!#IZ,!#6m$d!#6mH!#8q$SAMQ>bQ@a!#8t-@_!#6m3t!$2E$ANO2SAO!#8g'Q@!&puHdO2SA!,6:'AQ!#6vA`!#6v2a!#6v/!zl'@{!$%k&!vT%R!z^&!yo-?!#6v5A7QA6!#~H090Q@vQ4\Q!'F'+WQ!'F'%!#n'$ASO2SATO2SA!#5a$!#6d0bQ1VQAH!u#$!#[J&AV!#X74@u!#X77!'F-$!uj%!s]+!'F'3!sf%!t10W!#WL'@!y`$XQ@JQ@u!#U931bQA!&F-'AW!#kr2!sE%AT!sE4AU!s5&!'+=$@vQ!'?U'ASO3SAYO3SAZQ9HQ@vQAS!#7Z-ZQAW!#7Z2fp+01!#QK0AJQ!{F+!{52A=!#Mu&A[!{8%!xR@!#UE<!#U3:!s;'?}O1SA!#}Q4A!#}Q4A!#}Q&A!#}Q$A_Q!'7F:A!#}Q0!sA0!#}Q&ASO4SA`!$Df;!#3U7AV!#32'QAKQ!v;4!#7G2GQ!#6w0a!|-7!#6w0_O2SAb!#6w1ACO2QAb!#6w3!#}AAA!#}A'Ac!#6w/_O1QAc!#6wV>GQ<!$de$Q?PQ@_O4SAd!#:r,aQ4PQ?iO!#jM/]O2SAe!v}1MQ3zQ@<!#5U-!z7%!#Fx%Af!#6ID!#8P$SAgQ?3Q@{O4SAh!w|-z!#6L2AG!#6L%iO2SAj!x:0!t08!#6L1eO2SAk!#6L'l!#6LA!$dx&SAmQ@EO2SAnp!#U#$SAoO2SAp!#6X'!}2'AQ!$%8&O4SAqO4SAr!}/'!yS,@!#U#89DQAIQAYO3QAV!#6f3AO!#6f/!#^3$!s/$!|]%sO2SAtO2SAuQ!#6f:i!#5[$!sY$2SAv!#6f4AN!#6f<!s]%Q!s]+!#6f6AN!t11w!#6f'AOO2SAxQ@JQAN!#6f7x!t0+w!#6f6xQAt!sE4Au!s5&!v^&O!#6f,sO3SAyO3SAzQ9HQAOQAs!#6f-zQAw!#6f2gp+01h!yd6!|42!yP/!up%!#@3'd!#@3%{Q=v!#<y%!#~,,!|i%AeQAfO4SA|Q2UQ!y:@!#7CB!#7I=!s>'!-&e,A}!#7?4!#{c4B!,8~&B!'tc$B1!#7R/!$5}-A!,8l0!sA0!,8l&AsO4SB2!#7R/!up%!w$0!~Z7Av!#7X0qO!#eG?AAO1SB!${;+2SB4!},7!#7Z/B!sN$5!#7Z2aO2QB5!#7Z2B!,8<A!u]$O4O2SB6!#7Z-!s^$B6!#7ZWdQ<z!#7Z%gQ@z!#5G-!#T91!zI2e!zI%B7!zI7@<O4O4SB8!#87+^O2SB!,Sn0AgQ3z!#8w$B:!#V&,!#8:$S!#Dq%B!#{QC!$wR%B<Q?PQAQO4SB=!|`,AM!#9n,!#9a1!sj+!#7t1!#||$!s|%>!#7qAb!#G?2cO2SB?O2SB@!#7k&!#:f'Al!$#S&O4SBA!z0+!ya-A!#7h<jQAyO3QAv!$Fr3Ap!#P,$BBQ1!$Fr5B?QA5O2O2SBC!#7?1AoQ!$Fr6!sU%Q!sU+!$Fr3Ao!sy+D!#7/+pO2SBEQ9=QAog03=WSBFQ!#:z%g03>cSBGQAmQ@E!#wQA!,L}%BH!#wT+i!#wT4!,M'7BI!$i_~}!%DC+@EO2SBJ!$i2%SBK!saABJQ2~!$ibKBQ1C!t0&LQ1DQ@E!$ie8BM!#yoA3!#{c%b!w8<BHQ!vR+!#{',ip!%f@$!t=/!t:B2O4!$K+6BE!yf+DO!$K+4B!#]M&A6!#3F%!sM/BB!s5&!$?G'!{S%4SBNQ>s!{a'!tD+BNQBD!#<j2h!yj%!};%!#3X4!#361!#5M7A{!#DP$BO!w]&PQ@4O2SBQO2SBR!#<o/BAO4SBS!~;>Q3!$kHC3!sA1!#<~-!s+-<dO1SBT!#<N+UO1SBV!#<f4W!s95X!#<y&X!#<y$Y!$Kx0!#]V,!sd$!#{]8!t:$!#^48!te$!t$$ZO4SB[!#Mh5B8Q!#8d'!#8S1!wL%BC!#=<'!#Il$!vu+!#=<2GQ!#=40\!#6Q6!#=40YO2SB!'>a2B4O2QB!'>a3BY!#=4A[!#=4'!'>a/!s^$B^!#=4V?5Q=l!#=4$@:QAM!#:_-!#ZO1!#=41f!#=4%_!#=47_!#9u$!%o<,_O2SB!$df0B<Q3zQ@zO4SBb!#\C,}!#<=+!#NED!#?B$SBcQ?gQAl!#?E-Ag!u79B7!|v&d!|v&e!|v&fO2SBg!#?D,hQB!,l#?!#=e'g!#=e,i!#=eAc!#=e2dO2SBj!s9$4;O4SBk!zd,B>!$$6&!t`%l!~P'!z:,B!#=e5!#4x'B@QA6O4QBC!#n22@3SBmQAPQBRO2SB!t<$!#=m0!u'%21p+01eQB!&su$2SBo!$Ln4dQ!$Ln721!$71'BgO2SBp!#6}&o!$760QBQ!sh;!tL$!$74$!s_1!$MZ4!sS%dQBQ!ty'q!#>w'!u\%rQ9=QBQg03A@SBsQBPQ@4QBGQBO!#>pD!,0Y$SBt!#>p+j!#>p4l!#>p7uQ!#<5E!&-s4!-8D$!t>,h!t>5j!t>6!&>Am!#?n$4!--oJ@4!#>~4v!uo5!#=\%!#='%PO2SBw!$;q%d!#?4%d!#?4<tQBu!#?44kp!&#e$!tK/!w9B2!$Q]921QBwQBr!z3'qO3SBxeQBx!#>r'n!s<$!#u</g03BOSByQ?yQAPO1Q?yQB!+&J$3SBzg03C;SB{!}&'!#?6+zQBq!#?62i!xJ%!#6-/`Q!#6@'!#6/1!#\Z1Bj!#AE%!#>r'O4SB|Q2UQ!#3H?!#uY<!#>~1!#>r4!#?D1!s2+9O1SB!#Tf%SB!#T\,SC!$Q;4C1!s95!#dn$^QC2O2O3SC3g03DHSC4QBy!#>P%1FQ1IO1SC5!#>X+!sq$!#>s,!%>W,C0!#UL;B!#Ug%SC6O4SC7!#?6/B!#UL,!#8i-!#7V1!#?<%o!#?<,!#vA?GQA@O1SC8O1SC!#xl+2SC:!#826!#?F/C3O2SC;!#?F2\O2QC;!#?F2C3!#?F@!ue$O4O2SC<!#?F-!s^$C<!#?FWSQ>!$,m%@\QAgO4!vU,!#cI1!#?F1g!#?F$C=!#?F7zO!#fb/`O2SC>!|;1cQ3z!#@`%K!|7<!#=44d!#=42eO2SC?!|^,!#>Z$O4SC@!#@&A!#B8%SCAQ@:QB>O4SCB!#B>+B<!#@,9_Q?=!ui'@!wU$CO2SCD!#B7+CEQB!+&UD!#9#%!#@#&C!&9y0C!%&T$4;O4SCG!#3T+Bi!#B]-!zx&!zI-C!#V<6!$'q,!#5V%k!#5V%!'Ql$3QBo!#?g2E4SCHQBg!#w$0O!#w$&O!}>%IO2SCJO2SCKQ!#@04rQC!-Z1%CLO2SCM!#Vz1Bf!#?=3rf0!t'%2Q!sU+!#?31r!s^$!,7F$CNO2QBpQ9=QBfQBsQBe!#>q&d!#>qDk!#=V1k!#=V4m!#=V6!#>kQ!#Sf$!#<W=!ux1QBp!uy+N!#S52!sE%CJ!sE4CK!s5&4WQ?xQBg!#h|+CIO3SCOO3SCPg03FASCQQBgQCI!tL-CPQCN!#;,2j!vD%!z9%!|`/!{I/!z]2!{+/!#D#-fQCC!wz%RO2SCS!#;C'SCT!{0@!#htWr!#:G2U!#:Z4V!#:Z&V!{3%WQ9o!$d}+!#9o-!sd$!#:281q!sA&CIO4SCX!#:2/!#434!#3i7CM!#3C'QBaQ!v--!#:22GQ!#9z0Y!~W7!#9z0WO2SCZ!#9z1C:O2QCZ!#9z3W!#9zAX!#9z'[!#9z/WO1QC[!#9zWiQ>b!#9z%xQB<!uy%!v?&>!#9z>h!#9z%\!#9z6AM!#9z0aO2SC!&C?0CAQ3z!#;<$!#g=+!#9zEe!#9z2fO2SC^QA5O2SC_O2SC`!x>+O4SCa!#:$A!#<r%SCbQ@\QBiO4SCc!#@O,cQ4P!#<C&!#<61!sj+!#9O1!,yi+SCd!#9O0^!#9O,e!#<l+!#9v1!}p/g!w@,C=!#;D3!'BN$CgO2SCh!#TL+Ci!~3,!zd,D!#iS8?xQCDQCOO3QCM!#iS0BmQCS!|0$SCjQ1!#Rd:Q1VQCg!xs&VQ?rQC!#8s$SCk!s<$!s$%SCl!#z74CR!#z77!#S'3!v_&kO2SCm!sx'Q!sx+6!sx-L!sx@!t{&!$cO+!sm1!#SA6!tv&!uV'CL!uK0n!#SO'!vG%oQ@JQCLO1!#O+'CSO2SCp!s>$R!#{i3!t4+CpQC!$w~&CnO3SCqeQCq!#9['j!s<$e!#?95CS!#?9$CM!#Mi%CrQB{!x&'!#9]+rQCn!#9]2kp+01!%#h&!|=5!{s2!#62%m!#E@'SCsQC>Q!z0B!#MT]!s>-!#M:$SCt!#9;&u!#9N4!%R&4Cw!#9a&w!#9a$xQ!#M8-!#M0/!%QO0!sA0u!#9a&6O4SCy!#9a0!vU-!v-%!s2&!~B7Cl!#GQ,!#{;>!#Le$zO!#9i,{!~'7!#9i0xO2SC|!#9i2YO2QC|!#9i3x!#9iAy!#9i'}!#9i/xO1QC}!#9iV@<Q?!-P1$QAKQBc!#6U-!#@O1!#9i1i!#9i%~!#9i7g!#9i0bO2SD!&N60CbQ3z!#;'%!#cA'!#9iEf!#9i2gO2SD1!#9i$D2O2SD3!{u+O4SD!#eoB!#<a%SD5Q@xQCFO4SD6!#CY,A!#8[0r!#8P,\!#8P2D7!#6g$D8O!#<h+SD9Q!#<^1!tK+!#:J1!#e2$!t]%:!tF0D1O!#:J'D;!#=<+CdQ4P!#<O'!~R'!zW,E!#LsGCh!#4`%!,1y%QCl!#Ls2GPQC`Q!%3w/FQ2;O1SD<!}N&D<!~0$D=O2SD>O2SD!%S%+!#:D11bQ=[!s/$VQD!v`%SD@O2!sj%!x4$A!#:<5_!#9B=!sy'f0!sm-Q!sm+!#9B6!tT/C_!#9=%!tQ-B!#9B+`O2SDCQ@JQC_!#9&9!st+DCO2SDD!tS-BO!%2\71bQDDQD>!sM6D?!s5&!ws/9D!wk$`!%2M-D=O3SDEO3O3SDFg03H^QC`QD=!#9`,DFQDB!#9`2lp+01m!y]&!|4/!zm/!z%2!#AM6!}W,!#AY$hQD7!}W+!xN$8!#=7,!#Uq+DG!zn@!#:B<!#LY=!sP1!/;&&O1SDH!#9}1DIO1SDJO!#:=2DK!#:=%DK!{3%LQ@3!$6R8!sd$!#x<8!t=$!se$MQD=O4SDN!#:@/!#4C4!#3y7DA!#I5+C]Q!vP-!#:@2GQ!#:8/DO!~_7!#:8/DLO2SDP!#:82{O2QDP!#:82DL!#:8@!uU$O4O2SDQ!#:8-!s^$DQ!#:8W_Q?P!#:8%eQCA!uy%!v?&F!#:8>j!#:8$DR!#:86B!#Ha$DS!#:;+cO2SDT!wT15Q3zQBcO4SDU!#]X,!#:>Eg!#:>2hO2SDV!#:>%WO2SDX!xD+O4SDY!#:>A!#=6%SDZQAKQCdO4SD[!#@c,bQ4P!#<_&D!&cb7!#9]3kO!#9]+!&3V0D!/M~$4;!#=,-!#:%1!~W;i!#;`,~!#;`3]!~r0?rQD]Q1O!s9&!~z,!#FD$D^!{P+!{1-F!#:jA!#5u$D3O1Q!#5g$QDA!$Ho3D3!#`U/!#:[$!s/$!}g%_O2SD`O2SDaQ1!$Ho8DW!#:O%b!s\$SD!yX$d!#:N4D2!$Hu<!#8k$Q!s]+!$Hu3D@!sJ&SDe!#9~'D3O2SDfQ@JQD2!$Hm6Df!t$+e!$Hm5DfQD`!sE4Da!s5&!$;c$D3!#^o+D_O3SDgO3SDhQ9HQD3QD_!#9Q-hQDe!#9Q2mp+01n!yT'!{G4!z}2!yr5!#<8+b!#<~,!#E-+D0QD^O4SDi!y;>!#^jBGQ!#8R$j!#8R4k!#8R&k!y&%l!$G~0!#87-j!#8R%DMQD_O4SDm!$1P5DSQ!#3g'!#3V7Dd!~q-Q2UQ!uP+!#872!#;@,A?O1SDnO1SDoO1SDp!#8O-q!|D7!#8O0lO2SD!$x72DOO2QD!$x73Dl!#8OA!-n,'D!$x7/!s^$D!$x7W@zQ?g!#8O$B9QCb!#55-!#?q1!#8O1!&a#$SDt!#8O7c!#3h$u!#8O+dO2SDv!wx1ZQ3zQCAO4SDw!#\X,}!#6k+!$1hC!#:]%SDxQAeQD:!#:`-D5!{]?!uC%!#9R4h!#9R2iO2SDyQA5!s:&SDz!|?+SD{O2SD|!#;;'Q!#;'1!tw+!#8l1!y-$!'#?'D~!#8o0yO!#8o+!{-'!#9;1!#8o:j!wo,DR!#8o2E0O!#8o1E0!#8o5!#;~'E1!~Z'!{Q,G!#_989DQDXQDgO3QDd!#8_0CHQDd!#8_/!#Vd$!s/$!~[$E2O2SE3O2SE!'<l&!#r601bQDz!#8W$E5!s\$SE6O2SE7!#8_1Dc!#rA7!t6$2Q!sU+!#rA3Dc!sJ&SE8!#8W+dO2SE9Q9=QDcQBsQDbQD<QBG!#:<$!#rLAo!$2?$E:!#rO+o!#rO321!$2?6E;!$2?Xm!#sg1m!#sg4o!$2?~!$2?%!|&$!$2?GD<!/@%E!#tc7E9!xC+8!#tc5E9QE3!sE4E4!s5&!#g&$Dd!#<r+E!zF$<O3SE=QCQQDdQE2!tG-E=QE8!#<r2n!vp%!#5'/uQ!#5='!#5+1!}u/E!{%$>!#<]'!#5?$!|~@!#<ZD1!#Nk4!s>2JO1SE?!#<q%E@!#=+3EA!s95!+o&$^QEB!}b%C!#te0!#=?,!sd$!#Nk8!t:$2O3QE2O4SED!#=W6!vXCE7!vM;!#=W2GQ!#=?/EE!#4l6!#=?/ECO2SE!&yj2DqO2QE!&yj3EC!#=?@!uU$O4O2SE!&yj/!s^$E!+odWAMQ@:!#=?%aQD5!#9`-!#JY1!#=?1l!#=?$EH!$~g$EI!#:c$EJ!#4M%KO2SELO2QCA!#8B$M!#=K+eO2SE!-nf0DxQ3zQCbO4SEO!#_Y,}Q4P!#;J%!#=KD!#?Y$SEPQB9QD\O4SEQ!#?_+DZ!#=NVi!#=N2jO2SER!#=N,ES!#=N+ETO2SEU!#@:'Q!#@&1!tz+!#=N1mO2SEV!#=N&EW!~31R!#=N+!z}+!#=r1!#=N:k!#=N,t!#=N3X!#=N3X!#=N6!|&$SEYO4SEZ!|&&!{c-H!#ud;E>QE<O3QE7!#=Q0@@QE7QD|O2SE[Q!#=03!wL&rQ1bQES!vz$!#=3%\!t{+ET!ts+SE]!#N~4E6!%YnBEU!uV&!se+!#uQ,D{!se:!t&$\!%Yt-!se-!%Yt4E6!u$+D{!u$-^!#>L+!u|$_Q@JQD{!#uA,E7O2SE`Q@JQE6!%X#6E`QE!&,#$E^O3SEaeQEa!#:1'[!s<$e!%KM%!w4%3SEbQ@N!wB'!#9{+bQE^!#9{2o!'p3$!zv/EMQ!}m+!}\2!zn0\O2SEc!#F;'O4SEdQ2UQ!yS@!#9~<!#an-!#u>:!s/$>!$Z{'SEe!#9h4f!s95g!#9{&g!#9{$h!%Wx/!#ah-!sd$!#9{9e!$/}8>7O!%Wp$Ei!#:6/!v'%!vw0!#4U6E]!#3M/EYO!#u:?DoO1SE!#Rp+2SEk!}Y7!#:>0hO2SEl!#:>1EEO2QEl!#:>3h!#:>Ai!#:>'m!#:>/hO1QEm!#:>WgQ@\!#:>$C>QDZ!#6P-!#L$1!#:>1m!#:>%n!#PW1SEoO2SEpO2QC!%P2$Eq!#:8+fO2SEr!wb1PQ3zQD5O4SEs!#`4,!%n81!#sb,!#9;4j!#9;2kO2SEt!#9;-u!#5=-!&SI$!xj%O4SEw!#;@A!#=Z%SExQBaQD~O4SEy!#=`,xQ4P!#<w%Q!#<g1!sj+!#:01n!tQ$!s|%!%+U0E!$~b$!#:,$!~a'!#:Q1!#:,:l!vD,EH!#:,3{O!#:,2{!#:,5!#g,%E|!{v+!{O-I!#:&8@LQEcQEUO3QE]!$0h3D}QELO2SE}Q1!$\N>mQEo!#7e$~O2SF!&mt5lQ!$0LBEp!u?+!sg+!#9n&EKQ!$\N=m!$03'F0!$03?!tW%EK!sT%SF1!#9b'!u\$F2Q9=QEKQBsQEJQ1WQBGQEI!#Q0C!#Pb%SF3!#Op'21!#Q043!#Q06F4!#Q0RE:QE;!#PPI34!#Ov;2g!#OnI!#<{%}O2SF5!$[+%l!$[+%l!v7<F3QF4!$[+323p!'OS$!tHA!ut02!$[+<F5QF!yJ+1O3SF6eQF6!#>%'}!s<$!$4<6D}!#~Z$EL!$4<%F7QB{!{V'!t>+F7QF1!#>>12!u?$1!~='!#403!#3f1!~[/!#A0%v!~$,!#H90Eu!#GW'!~8-!#4N,E|O4SF8!~<>Q!$4tAG!#>z6!#?$1!sV-!$[B'F!%Qo,SF:!s3/;!s/'!&Pb,!s9'!&VQ$^QF!&VQ$F>!$5-/!#>j-!sd$!#>j+!'9}-!t=$!se$?!sD&!%B5-F!%Rt%SF@O4SFA!#RH5EqQ!#:Z'!#:I7F0!#9L,Q2UQ!w&+!#?82GQ!#?0/FB!#6_6!#?0/F>O2SFC!#?02kO2QFC!#?02F>!#?0@!uU$O4O2SFD!#?0-!s^$FD!#?0VB<Q@x!#?0%]QDx!#;P-!#Mb1!#?01n!#?0$FE!#?02FF!zv$D!%-E$FG!#?,+gO2SFH!wc1xQ3zQDZO4SFI!#fM,}!#=1+!#R?C!#AA%SFJQC>QEW!#AD-EP!}:6!#?|@k!#?|2lO2SFK!#?|,FL!#?|+!~+;FL!~+9b!~+%r!uA9!#?T1oO!#?T'F!%#_0FKO!#?T'!{8+!#?x1!#?T:m!#?T,n!#?T2FNO!#?T1FN!#?T6!#Bc&F!&|K&!{s-J!$6`GEV!#7+%p!$6`%F0!#i@3F0!$\P0FQ1KO1SFP!#iH%FP!~[%QO2SFRO2SFSQ1!#iH6!ux1nQ!zc%SF!#S5$!sn$SFUO2SF!%Tr5E~!$6c8rf0!tP%2QFV!#ib:!sf%!t4+O2SF!%Tr+F0O2SFXQ@JQE~!$6C4rQFX!t0+W!#eO5FXQFR!sE4FS!s5&!#Vm$F0!#eO+FQO3SFYO3SFZQCQQF0QFQ!#;:-ZQF!%Tr2!vR$2!,=B0FGQ!~$+!}o2!ze0TO2SF[!#:e'!#6^%!yJ?!#eOfL!#9z+!%U94F]!s95!%U9&F!%U9$F_!#eL;!sd$!#RO8F!%U9&FQO4SF!%U96!vUDFV!vJ;!#:&2!#R?'nO1SFaO1SF!&A:-Fc!}E7!#::0_O2SF!&Sd2FBO2QF!&Sd3F!%UIAF!%UI'F!&Sd/!s^$F!&SdWBcQAK!#::$D0QEP!#66-!#Mo1!#::1o!#::%f!#::3gO2SFhO2QDZ!#4m$i!#:=+hO2SF!$w]0FJQ3zQDxO4SFk!#c<,!#:=$b!#:=H!#<N$SFlQC]QEz!#<Q-Ex!#:=Sl!#:=2mO2SFm!#:=-n!#:=En!#:=7!#=K$Q!#=;1!uA+!#:=0!0I9%!uS%!sC0QFmO!#:=+!{K'!#:a1!#:=:n!ut,FE!#:=3pO!#:=2p!#:=5!|P'SFq!#3q&!{v,K!#eo;F[QFYO3QF!%Wl4FV!#:$2E?O1SFr!#:$&r!#3@$sO2SFtO2SF!%Wt;!#:-4oQFg!uN,!#:'$!#JF%FrO2SFwO2SFx!#:84FU!$6M<!t`$2Q!s]+!%XD6FU!t4,O2SFy!#:8+VO2SFzQ@JQFU!$6U6Fz!t0+y!$6U5FzQFt!sE4Fu!s5&!$$R$FV!#:8,sO3SF{O3SF|Q9HQFVQF!%XD-F|QF!'Qm222!#Sa$!}i0iQ!}{+!}j2!z`0vO2SF}!#Bq'!#6l%!yE?!#:8W!#Mn13Q!#x_&!#9o$!%Wi4G!%&94G!&TN&G!#LZ$G2!$6|;G0!#:=<!%X?&FsO4SG3!#:=6!vZCFx!vO;!#:=2GQ!#:,/G4!}57!#:,/G2O2SG!%Wt2FcO2QG!%Wt3G!&TAA!uU$O4O2SG!%Wt/!s^$G!%WtWCAQAe!#:,%TQExO4SG7!#6%+!#HK1!#:002!'ou%G8!#:02G9O2SG:O2QDxO4O4SG;!#:0+iO2SG!0'g0FlQ3zQEPO4SG=!#c<,}Q4P!#7e%!#:0C!#<D%SG>QD0QFM!#<G-FJ!#:0Sm!#:02nO2SG?!#:0,G@!#:0DG@!#:08Z!#:0$j!uA9!#:01!$[Y$!uS%!$]<0G!%%i+!{>,!#:T1!#:0:o!#:0,f!#:02GBO!#:01GB!#:06!+6y&GC!|@&!{y-L!$7L;F}QF{O3QFx!#:01~QFxQFhO2SGDQ!#9_4E!#9b:20QG9O!#9b/!#9_,GE!sD&SG!&S{'SGG!tC&!t&+Fw!#8t&!tO$H!sX%IQ!sP8!#:y$SGJQGG!#9y%GJ!}J%!s1$QGJO3eQGIQ:7QFgQFw!#8D$!si'!t8&xO2Q!t8'KQ4^QFw!s6%!#8o&GK!sp&!s5&D!s5&!'1s$!vL%3SGLQ::!vZ'!sb,LQGJ!#9S23p+024!z00G;Q!}F+!}52!z'0!{[$M!#XT+GN!}K%!xk@!#x9B!#Lb4!#9n0!%TV&SGO!#994!&QA4GQ!#9L&Q!#9L$RQ!,|::GP!#9L;!t:$2O3Q<mO4SGS!%zv;!#6&7GF!#5O'QG<Q!vE4!#9L2!#9O$aO1SG!%W;'O2SGU!|Y7!#9T0RO2SGV!#9T1G4O2QGV!#9T3R!#9TAS!#9T'W!#9T/RO1QGW!#9TWbQB9!#9T%vQFJO4SGX!#<|,MQ4PQEP!vH$!#8n'jO2SG!+Ei0G>Q3z!#:<%Z!#\V,}!#:<5!~{51!#:V21!#:V%[!#:V3\!#3K<]!#7`,SG^!#:-D!#<E$SG_QDTQFo!#KH-Fl!#:-Sn!#:-2oO2SG`!#:--a!#:-Ea!#:-8!zk+!uA8!#:-1!sZ%!uS%!$U,0G!$Vr$4;!#Ou-!#:R1!#:-920!ut,G8!#:-3cO!#:-2c!#:-0SGdO2SGe!#4M'O4SGf!#4G&!|Y,M!#:483fQGMQG:O3QG!&T,0!'Dg5!#3L%k!+Hj&GgO2SGhO!&EO52!ti$!&Sc'SGj!s|&!'DE3!sf$!sP,!#9j21C!sH$O2QGj!#9g&iO!'DE0!sG%SGk!'DE%G!#8\/k!t+$!#9@&!'DE$!tC+!'DE>GgO3O3SGl!'DE+!s9$!t$+lQG!&Tp224p+025!yf6!~_2!}w0EQG]Q!};%O2!~w&SGmQGYQ!}$'!xB@!#L;Q!s%-<gO1SGn!#9F4o!s95p!#9Y&p!xl%q!'C|0!#9>-o!#9Y/!'C|-!t:$2O3QGgO4SGr!#9Y5!uo%!s2&!#5M6GiO2SGs!#4C%!v>2!#9\2GQ!#9T0t!{y7!#9T0qO2SG!+O-2GUO2QG!+O-3Gq!#9TAr!#9T'!+O-/!s^$Gv!#9TVD5QB!+N?%ENQFl!#4p-!#G'1!#Di=2!#8l22!#8l%w!#8l3x!#8l:Q!sA%O2QE!#L^%y!#:n+kO2SG!+,U0G_Q3z!#;V%{!#]/,!#L^$x!#L^G!#<G%SG|QDvQGA!#Jn-G>!#9VS!$TC&SG}!#9E%~!#^L%SH0!#9\,H1!$4',H!s;'3!#9b5H1!$Fj+H4!sO&!s\$6O2SH7!~@&SH8O4QG!+\rG23!#9q+H9!uZ0H!tx$:!#9t'!|;'Gb!#9tG!#>b,G[!#9t2H;!#9t2H;!#9t1H<O2SH=!#>`+H>O4SH?!#4[&!||,N!#9w5GlQG!&XR0Q=KQGe!'zG$H!1:7$!#9N/=QQ1VQH<!tc%=!+-'$H!%&&5Gd!#_31=TQH!%%c8!sz%Gd!sz1!%%S+GeO2SHCQ@JQGd!#^|3=QQH!'gQ$O2QH!%%@3!sE&\!sE4H@!s5&!'mb$Ge!+53$HDQ=`QGeQ!'yF2HDQH!%$s225p+026!|r1yQ!}++!|s2Gs!|s+SHEQ2UQ!wo@!#9LB!#Kz-!s%/!s8/3Q=LO1O1SH!'VX%SH!'VN4HH!s95I!#9c%HIO2O3SHJ!'yH/!%a<-HH!#9c/!%;M-H!'V|&=NO4SHK!#9c/HE!#3p8!#3_$!}@2H!+m[&!#3u$!}r'H>O!%aJ@!v?'A>O1SHLO1SHMO1SHNO1SH!#O@+2SHP!|87!#:6/HJO2SHQ!#:62tO2QHQ!#:62HJ!#:6@!v'$O!~D$R!#:6-!s^$HR!#:6WZQC!0FH%ErQG>!#55-!#G31!#:6=3!#:623!#:6$HS!#:62HT!#:6;HTO2SHUO2SHVO2QFJ!#N%0lO2SHW!xd33z!#<;$!#]5+!|A$!#Bm$O4SHX!#:9B!+B7%HY!#VK,oQ4!$p7%HZ!#=@-G_!#:JR20!#Lz12!yO$[!#:D-\!#LzDH\!#Lz2SH]O2SH^!#=^%SH_O4QG!+D$G24!#:8,!+>P0H[O2SHa!#:8&!#47'!#:_1!#:8:!#@-,Gw!#:83b!#:83b!#:82!#MQ$D!uG$dO4SHe!}b+!|{-O!#M-8=]QH=!'}t$HA!$G33H:QH7O2SHfQ1!%Pu;H[QH]!t['g!#:@1H0!$G+CH^O!#Q^&!se+!$G+&H6!se;QH[!$G&'!s]-!%P77H0QH!&5^%SHh!#;6'!uQ%iQ9=QH6QBFQH3QH5QBGQH2!$G$D7!}S&j!$G$+7!$G$49!$G$6Hk!$G$CSHlO3!tY$4Q@EQHlO3!$Es/H:O2SHm!u2$0QBFQ!#CU%QBGQG}!sY'!$F2$20!uA<HjQHk!$F247p!'s~$!$F2O4!$F4<HmQHi!ws'hO3SHneQHn!#>a'f!s<$!$F46H:!$6-$H7!$F4%HoQB{!zW'!#>s+oQHh!#>s26!wm%!}D&!#5'9!#4r1!}h/!#Bb%c!#Af-!#;d+G<QH_O4SHpQGzQ!}'B!#?I6G!#?U6!#?[73Q!%Sc'Hq!#?%4r!s95s!#?<&!-PL$Ht!$E[/!&9b-!sd$!#?<+!sA0!%fF'6O4SHu!#?<0!vn-!uy%!vt0!#5y&Hg!#5n,H!&k{%!#Qv9!#>f0v!#4i6!#>f0tO2SHw!#>f1HPO2QHw!#>f3t!#>fAu!#>f'x!#>f/tO1QHx!#>fWxQC!'^g%FHQG!yC$!#F3-b!#>iJ4!#>i24!#>i%z!#>i3!$Y,,!#>i2{O2SH|O2SH}O2QFl!#>i0mO2SH~!|%33z!#@n%!#ap'!#>i$!#Rd$I0O4SI1!#>lA!#Ab%SI2!#X1,!|x7!#;h:!#A`,HS!#;h2I3O!#;h1I3!#;h1I4!}x:!#C;'|!#@1S1!#@12!t7$5!#@1,I6!#@1DI6!#@13I!%MK$!#CP$SI8Q!#CF1!v^7p+0!,gm%!w/%9Q!'9o&!#Ci'!#@B1I!#@]$EPO4SI:!}L-!},-P!#>p6!#7G4a!#7G%^!$FO%Hg!$3M3HVQ95O2SI!|L$!#?,0!w&%H|!vA&!/9\$I<!#RG4H!$2T29:Q!sN+!$2E6HU!sz1=!#>7+VO2SI>Q@JQH!$2E7I>!s\&QI=!$2E5I>!/4+&!sE/I;!s5&!#{K$HVQ9FO3SI?Q9H!s4$!#;g-I?QI=!#:O27p+028!wx&!|f/!xu5I!#E39I5Q!yX%SI@O2SIA!#6}'jQ!xW%SIB!xZ>Q9nQ!/%~=!#4n7I<!#3V+H~QI0!#]r$!t6+!#882!#8;$NO1SIC!#8@,ID!z97Q!/%p1Hv!/%p'9tQ!/$yUEPQD!,-<$QFjQG|O4SIE!v},H!|K$G>!#5t0nO2SIF!wH12Q3zQG_!#]s/}QGs!}r+G!#`rC!#8m%SIH!#Wf,!#5qN!#8h,Hz!#5q3I!#5q3I!#5q2J!#5q9!xS'HY!#5qS2!#5q23O2SI!$VI-I!$VIEI!$VI3SI!#\j$!z$%SINQ!#:N1!v^7p+026!#5q,O!|E:KQ!t+%SIPO2SIQ!|E'!#;?'!}#2I!&,E$ExO4SIR!t_%!&SL&!{/-Q!$/J;H}!/+a$I<!$UV3IA!$UV33Q>WO1SITO1SIUQ!$B\$IUO2O3SIVO2SIWO2SIXQ1!$U^8IP!w-%!sY$2SIY!#6^4I@!$UF<!s]%Q!s]+!$UF6I@!t11Z!#6m'IAO2SI[Q@JQI@!$UF6I[!t0+ZO!$UF4I[QIW!sE4IX!s5&!$FD$IA!$B4+IVO3SI\O3SI]QCQQIAQIV!#6{-]QIZ!#6{28p+02!&R[6!~|2!#C:/!{l$!#C@=5!#C@25!#C@$I^!#C@2I_!{Q+!#C@2I_O2SI`!|J&aQ1cO2SIbO2SIcO2!#4Z&IFQIGO4SIdQ2UQ!zK@!#cwEG!s+4!s>4!zK%!%&:'SI!%&24Ig!s95!1Kd$^QIh!z|%i!$Vt/!#KF-!sd$!#Ka8I!%&`%SIjQIVO4SIk!#:R/I!%&5,!#3/4!~d+IY!~F-!}}%!#Kd;!#:J0l!~A7!#Kd/IiO2SIm!#Kd1IDO2QIm!#Kd2Ii!#Kd@!uU$O4O2SIn!#Kd-!s^$In!#KdVExQDT!#;N$G<QHYO4SIo!vH,!#D_1!{PD6!{P36!{P&p!{P4q!{P=q!sP+!{J$rO2SIsO2QG_!#<~0oO2SI!1Oh0IHQ3zQG|!#`a/!#<~$!#9#%uO4SIv!#=%A!#>Z%SIw!#dN,!#=%N!~Q-I^!#=%3!#yY,!#=%%x!#=%2y!sE%!#=%2!#42'I2!#=%S3!#=%2!tZ$z!#=%-{!#=%E{!#=%4|!s4$!#41$SI}Q!#A[1!v^7p!#^h$SI!,[6'J0!#Kw'!#B%'!#=@1I!%Vn$FJO4SJ1!}_-!}@-R!#<[8?xQIQQI\O3QIY!#<[0>hQIc!$&E$J!$1S63QIr!-<Z%SJ3!#;z1Ib!#;r223f0!-=i&!sU+!&x53Ib!sy+4!#;j+cO2SJ5Q9=QIbQBsQIaQ1cQBGQI`!#bjD:!|h%J6!#bj+:!#bj4<!#bj6J7!%TvW28!ss$!t>,8!t>5:!t>6Q!1fL7!&u97J5!vj+4!#>T2!sE%!#zU%!#b8&!sM/J!s5'!&g?'!xW%4SJ8Q>s!xe'!tD+J8QJ4!#>Q29!u<%!zO&!#3@,!{O5J0!#E/0!#5v/QIzQ!|8&!|{$J9QIUO2SJ:O2SJ;!#9z'YQ!{A%SJ<!{D>Q!$GX[BUO1SJ!/Dg4J!/Dg4J!/Dg&J!/Dg$J@Q!+aI:J!/Db<J!/Db&BZO4SJA!#Pf;!#9p7J3!#8H+ItQIu!#Mf$!v;+!#=:2!#Pi'MO1SJBO1SJ!#=J-JD!#306!#=J/J@O2SJE!#=J2lO2QJE!#=J2J!/DOAJ!%$G'JF!#=J-!s^$JF!#=JVFJQDv!#=J%YQI2O4SJG!zI,!#[?$G!+Q\020O2SJ!$iR0IwQ3z!#>2$JI!#VY,}QGs!#7s&J!/DUD!#>~%SJK!#aW,!#;rN!#>s,Ip!#;r2JLO!#;r1JL!#;r1JM!#;r9!yb'IH!#;rS4!#;r25O2SJN!#;r,JO!#;rDJO!#;r3J!$zq$!{7,!vr8!#;o18O2SJ!1cM'JR!#3l>JNQ!t2&!tu%S!#NJ&JT!#3i'!#AP&!#4^1J!#Sa-O4SJU!|r&!|C-S!#<M5!#6\+sQGiO4QJ3!#a43J;QIWO2SJVQ!#<P31VQJSQ@hO2SJ!sJ$X!#QO4J:Q5aO2SJYQ!$l`6!#PH%!s`+!%T#,J9!1Cc%21Q5`!sP&!#RA-<7!s^/!#ay/!sd$@!$GW$JZO2Q1bQJY!sj$g03IlQJ9QIU!#;_1!xt3!yz;5!yz36O2SJ!$$o-J!$$K+SJ]!y|&DQ1CQJ!05f&!'4:%J^!#<c'!tMK!#zY$O2SJ_!tP+8O2!tM/`!z}1SJ!16|1!uc,21!t066!uW37O2SJb!}76Jb!tE/c!|hFc!|h5!-}H$Je!vF0eO2Q!v;5!t}88!t}39O2SJf!t}7f!t}/g!t}Fg!t}5h!s4-!vs3!wY&!u;'_!u;8!u+%9!u+/SJi!ss4p!#C{'SJ!$$5,<!#C14>!#DI7k!xT$!#6+0Jip!#E4%!u~-l!u~,SJm!u70m!u73!#6{?;!wO3<!t7/!w42!v[5!sz8:!sz3;!sz&SJn!ty0n!ty2!st8<!st3=O2SJo!v+/pO!%ti66h!#7P,o!yq0Jp!y^Fp!$Z87!sT$!0~1'@EQ1CO3SJqO1SJr!s<&!{_>=!uD3>O2SJs!{_7s!uY/t!u#Ft!u#7SJuQ!-]X$@EQ3HQJ!'f$$!sh%!s3+O!-]`,!s;&QBL!-y</!uK>>!uK3?O2SJv!uK7v!uK/w!uKFw!uK9x!si&yO2Q1BQJ!#Tr$!xv'Q6rQ!sI&Q1B!wl&2SJ!0=:$!s7%!uH@?!uH3@O2SJ{!uH7{!uH/|!uHF|!uH9!$OL%J~!|-%J~!-a03!sI&QJq!y~&3H!u:?@!u:3AO2SK0!u:6K!$P^-K1!u:EK1!u:8K!sW'!-be/!s<'!u,+!wAAA!u,3BO2SK3!u,73!u,/4!u,F4!u,95!sW%K5O!-d'0!s?&SK6eQK6!#3W+!tw%B!tw/Q!~[2!sI%C!#>6&K7!};0K7!tN&Q1V!s3,!};/!s;&!};9!t'%D!t'+!&Nf$SK!0m=%K9!sw&!{s,!sI&Q!{h8!su%E!su+:!su&;!zH%K;!zH4!sI&!zH6!sr%F!sr+!$Rn%!y$2<!se2!tY2G!se+=!w`&=!w`3!s?%SK>eQK>!w`$!#;,?H!yk3I!#;,=!x:-!s{@I!s{3J!s{9SK?!xl1?!wf&!xl$!s3'!xl0!s;%!xl4!t]@J!t]3K!t];!#s?$SKA!yF&!'Tu$!yF0!#sb%!yF3!tO@K!tO3L!tO;B!tO&!/:F%K!/:F3Q!sI&!yx1!tL@L!tL3M!tL;D!s8%!zR2D!t?2!ueDM!t?3N!#C&/KE!tB/F!s;&GQKF!{23!sB'HeQKHQ6h!t=9N!t=3O!#B4&K!&'E$!zu,!sf8O!sf3P!sf+J!z]1!$$1$!z]&!s3'!z]0!$$S%!z]2!tE8P!tE3Q!tE+K!un&!-u|%K!&rn&!zE-!sI%!zE3!t78Q!t73R!t7+!#W[$SKN!z,&N!z,5!#W~%!z,/!t48R!t43S!t4+!'Xb$!ym3O!t#2!u5;S!t#3T!t#+!$#1%KP!yO3!s?%SKQeQKQ!#:=+!#QECT!t:3U!zx/!#;j0!#:w2!t'DU!t'3V!t'8SKR!z41R!sF'1V!s3,!z40!&y1%!#;Y7!teDV!te3W!te:S!vs&!0G~%K!&-%&!zT-!sI%!#<;8!tWDW!tW3X!tW:!$;T$SKV!zt&V!zt5!$;w%!#<u4!tTDX!tT3Y!tT:!&Y%$!{<3W!tG2!uuMY!tG3Z!tG:X!t1%KX!{\3!s?%SKYeQKY!/5^L2!+c@%!/5^,2eQ!/5^02!'/>'!#TT$!s5'!zE-!s=,!/RZ42!2\i%KZ!yR&!-Zp$!yR-!sK,!/5r42!&b`$SK!1fB%K[!x_3!sK,!/5r12!'T4&!//:1!s>'!/5r02!&:u$!s0$!v{1!sC,SK\eQK\p-!$[U$!-\Q5s!0TrC!s=9BK!-2WDg03K<SK]!sE7f4O6O7!2mfD!2l8-6!1GiLn4__p!2jw$n!ut,!#3z$3Af3!wU+!0Sz$2O2Q!2jo0!/$n3nf!sS%!{n'!#Ld7!&hL22hO2SK^!sP'!#Ld-^!#?K-_!#LdE_!#Ld6!sf&`!t?+kQK`fYp+02L!/GJ+!#USE!&}n22gO2SKa!u07a!u0/b!u0Fb!u0<O2ei2o3H4!%~_$oi2p3H3!x@%pi2q3H!1ng%qi2r3H!1o-%ri2s3H!2m]%si2t3H!2m|%ti2u3H!2nC%ui2v3H!2nb%vi2w3H3!$_A$wi2x3H3!/e8$xi2y3H3!tP%yi2z3H!yj&z!s+$!/+^~!/+^~!/+^=i2{!1rf&!u`%{i2|!s8&!wQ&|i2}!s8'!vF%}!$$\5!#dy$Q!#dQ'9!#dQ4;!#6;/!}+&!'zt~!'zt+IUO2SK!/6fHKc!s^,5`!-@q,!'zyDIU!#8v$IU!s`%!&W]F!$gv&J;O2SKdQ@JQJ:!$Rq6Kd!#q`'Z!$Rq5Kd!$C&&!sE/JV!s5&!$Fr$J;QI\O3SKeQ9H!s4$!$Bt-KeQJ!$Bt3:!x%%!#vi4!#{~1!#uc-!$[w'!$:M=7!#3N+!$:M$7!$:M$K!%j\3K!%c'1!s0&rO2QKg!sP+cO2!%=b$KhO2SKiO2!#}^%SKjQJHQ!#||&!#w??!%:=K!$+T0!$BW5K!0Y@4Kl!$+@%KlO2O3SKm!%_6/!0I>'1FQK!0Xe&!$B<&K!-b36!uO%!wT&I!$]>3!#{Q&JX!#{D%!$$&+!v%2!$+62GQ!$'~/Ko!#za6!$'~/KmO2SKpO!$'~0JDO2QKp!$'~2Km!$'~@K!-b0'KqO!$'~,!s^$Kq!$'~WlQE!-@d%GzQIH!#~~-!$;/1!z{G8!z{38!z{&r!z{4s!z{=s!z{6tO2SKuO2QHY!z{%v!$,^+!wR$w!};1KQ3z!$-F$Kx!$1x,Z!xZ$_O!%:FF!$/7%SKy!$Y>,!$,[N!~%-K!%]?3Kz!uw,!vj%Kz!$,[1K!&SR$!$,[3!#3e+w!$,[;J!%#n6!#~-%O2SK!$AU%!~h&}QJ!%sjH9!tV+SK~!$+a?[QK!$9O+!$%X+4;!$D`-!$,M1K!$m;$G>O4SL0!ti$L!&c,&!|{-T!$Wb;JT!$B,$J!,Jm/AQ!/O7&25Q!/O7&!%%n%!/Ou$A!2{l$p+02!yh$<!#3Y3vQ!yx+!yg/!vF2<7!#3Y-!y}-!u=C4!$,8,;QBmQI~QKiO2SL!,kx6!}$1VQKt!yK,L3O2SL4O!$-l/!zL&!%$~AKuO!#EQ&!sg+!$-s,Kh!'RG?!t\$!%%0'!sg-!&I4927!s{&!u1'O2SL5!$EN'!ut%6Q@JQKh!&[x,I~O2SL7!&F;$27!%#/%7!$E^;JjQJ!%#/5!,7j$O!&F;iL7QL!+:-&L5O3SL8eQL8!#?T&L!s<%!%#,6I~!$nd$Ki!%#,%L9QB{!xm'!t>+L9QL5!#?i2!zi&!zfV!$3Q'!{|%6!{|,5!{|+O2!{26SL:!{5D!%#9J!&EC'L;!#>R3L!'HA$^QL<O2O3SL=!$~f;!sd$2O3QF?QF@O4SL>!#>R/!u$%!v1&!#5?3!#4t'L4!#4L,!#4'$!$m<>JBO1SL!%y3+2SL@!~87!#>L/L=O2SLA!#>L1KoO2QLA!#>L2L=!#>L@!u]$O4O2SLB!#>L-!s^$LB!#>LVG>QEr!xb%HWQIwO4!#B#,0!#>LS9!#>L29!#>L$LC!#>L2LDO!#>L:LD!#>L4L!#_$$I2O!$D~/!sA$!$Ll0KyQ3!#@f&F!{rH7!{r,6!{r-SLG!{u/!,MR&LH!#?'A!#B<%SLI!$[C,!#?'N!#B1,Kr!#?'2LJO!#?'1LJ!#?'1LK!#?'9!#Cm&J!,sm0!$:Q$!#BE&LLQ!#B81!u97p!$6w$SL!3-%'LN!$Y/'!#42'!#>o1LK!tn%O!%,W$LP!}%-!|Z-U!$~'GJQ!#6E%u!$~'%L4!%QL3L4!%QL$LQQ1!%QL8!z{2VQLE!vg-R!vg,SLSO2SLTO!$DB3L3!%Ql4!sN+!%Ql6L3!wf/SL!-pB+L!xP$VQ@JQL3!%Ql6L!-k#'L!-k#6LV!%Ql&!sE/LQ!s5&!%AZ$L4!%Ql$LWQ=`QL4!%Ql3LWQLU!#9p2<p+02=!xF&!{j/!yF5LN!xd1RO2SLX!#6j%SLYQH~Q!xjD!$m-H!#9a1!#QK,!%Qr'LZ!#9a4[!s95\!#9t&\!#9t$]!%Qr/!&Wv-!sd$!$ly8!t:$!%Qr'L^!#:40!vS:!v/%!|y8LT!#40&!|B&!#42&_!#Qc9!#:=0`!|a7!#:=0]O2SLa!#:=1L@O2QLa!#:=3]!#:=A^!#:='b!#:=/]O1QLb!#:=W_QFH!#:=%~QJKO4!vV,!#Jh1!#:=F!&243:!~:&c!#:=3d!#:=<d!#:=5!09r$IH!#:=03O2SL!,4^0LIQ3z!#<W$I!3>59!#:=18!#:=+7!#:=/g!#:=,!#7c$!#R?C!#>&%SLh!#Xr,!#::N!#=w,LC!#::3i!#::3i!#::2j!#::8!#?['Ky!t\0!#R?/`!#R?2J!,,<&!#>V%L!$l`H;!tH+!t:0!y@2VQLe!u/+!sX$4;!#?;-H!'0F0L!'i_$!#>f&O4SLk!#54$!}=,V!#Q}8=]QLX!%Qo$LT!#:c'!#6x1!~R&!~37!#6&Q3!s>6!,>R,L!,ID4Lm!s95n!#6/&n!#6/$o!%s`/!#6//m!#6//!sA0!1:n-kQ1FQA3O1SL!%te$kQL!%te$LqO4SLr!#6Mb!|g&EQLSQ!1{,'O2SLs!#6e7!$fW=!vX$HLO1SLtO1SLuO1SL!'xg+2SLw!#6zDoO2SLx!#6z2`O2QLx!#6z3o!#6zA!%ta'Ly!#6z/oO1QLy!#6z8!z_'w!z_C3fQLT!%|S+Lq!#Qn$zQLs!/>-%Lz!v|,!#@Z%TO2!w+/!sR$]QLT!xF$q!/>3$!wO06!&$X1LM!&$X&lO2SL{O2SL!/et-@O1SL}Q3=QL}g03K`SL~Q1]fVf0Q4h!~;&@Q5<!s8$5IQ4hQ4\Q3^Q?yQL!%'W$2!/ks$T!st%M0!/7K/0!sh-!/ig&Ep!#qv$iO2SM1!0yu+O1g03L`SM2!t%$SM3O3SM4O2SM!/f2+M!/f22!#3q$L!#^C$!sD%;sQM2QLGO1SM7Q;sQ1UQ!u\'Q!uW&!sf&M1O2SM8!uc3QM8f0!uN$!uF4M5O3i2~1l!t_$~Q3GQ3=Q3>Q3=!t6/f!up0M8Q!uD%9!sy;!uU%g03MeSM:!u'$!sb$U!vT0:!vT&;!0}K,M<O1SM=O2!sU%!uN&;O2SM>O2QM7!s%$:!y$$sQ1@!#v&$SM?!sV$O1!s,'M=QM!2~,$;QM!4;O%!sB&!0lE%;QM>QM=g03NBSM@QM<QM;!0iq%!s2%M;!0ln+!t}%EQ1i!xQ-2QM<Q5w!uB'!s@+3O4SMA!sc&!so%2Z!s2%O2SMBO4O6O3O4O8Q2Z!xO$7O2O8!{-$!vF&M=QM7O3SMC!s6&>!s6$O3Q2XQ1@QM4Q1@!wi'p!1`[%!wk,W!w/0<!w/&D!z]/QM2!#?@29!#?@+!'}s$!#?@%MEO1O3SMFO!1BL&kQ2ZQL}QM5O2QM9f0O!$#O$g!zP&!u#$4hO4g03OR!s8&;!0bA-25!0bA/MGQ4f!s@-4hQM>f_!vV$!0tp0!sI'O2SMH!#51$!0ts,!sn$O2QMHO!0ts'4h!#5X%aQ4hQ5h!sj-1O3e!x|'!yH$M@!ww$<!xw';!s5&MB!x='!y1%A!x2+<O6!#3R3!%ta$2SMIg03Pi!s7%!&G$3LMO2!~J&SMJQ4^!~\-6!~E6UQMJ!~:2!s9$MI!~;9!sL%MCO2SMK!#Oe%!sy4L|!sy4L|!sy<!sn%!/FE$LMQ4YO3SMLQ5WQLM!#7@%!#PF%L}g03R:!u-&L!x?$IO5SMMQ!t[/!s5$QL!/ml22=O!/ml,!#5%%SMN!/m_'2=QM1Q20QM!yB$20p+01M!|u&2!{r$!/mN5!$b2%!$&j+=!$&j4?!$&j7e!#88'!|1+:!x#%O!#mW%!si$MO!s1+25O2SMP!$2w+!sg%=!sg,<!|r+SMQ!$+'8!1<ss7Y!1eYNZ!sS$ZO!/n\H!t}$!/nS'!#3z%RQMR!v2&EQM!0V1$SMSQMS!w'&!1e4&2A!0qDH!/n<02!%'L$!/n</!yS$!/n<$!yH$O!/n<-2>!xS%!#M';!s+$G|QFj!#D1$IFQKy!#Jj-!#][1!#PvF;!#Pv2;!#Pv$MT!#Pv2M!$-F$!#Pv6MU!#Pv4M!'zj$Iw!#Pv04O2SM!$%&0LhQ3z!#S8$!#x72!#G5&ME!#PO,!#MX$!#POC!#T<%SMX!#H4,!#PON!#T1,Lc!#PO2MYO!#PO1MY!#PO1MZ!#PO8!#Iv+I!t\0!$u7%!#TH%!#T;1!u67!}`&SM[!#P2B;Q1VQMV!tj-!#_b$!#P5$!#U3@E!vE&M\!uE,!#GT-!tJ7MZ!s>$!#UA&O4SM]!#I72W!#OzA!#Oh4!s>5!s/'!1cI+SM^!#Og2!s$3SM_!#Ow%M_O2O3SM`Q52g03SN!#O^%!3r&-!sv$!#Oy+!$1g-9!'yu&3lO4SMa!#O[%!ua&!#NM2GQ!#N5/Mb!v$'QM!'xs,SMc!#N9/M`O2SM!&|#2LwO2QM!&|#3M`!#N9@!tq$O!z}$!&|#/!s^$MeO!1CC3W!#<?%M[!#<?%fQ4h!#?:2MEO1SM!$7V$MF!1C@VHYQG<!#5&%tQLI!{e/!#ey1!#5&F<!#5&2<!zs%!#5#2h!#5#<h!#5#5!#[y$JK!#5#05O2SM!&gX0MXQ3z!#7A$!#n^2!#^w9:!#<i+!$-C$!#F]&k!#5N-H!#5NH!#8l+!tC8!#5K@!#8^,MT!#5K3lO!#5K2l!#5K2m!#5K8!#:B'Lh!t\0!#^t$!%%4'!t['!$vg+l!$J\7!#9M%M!%q\H=!#4T8!yJ2VQMi!u?-!'SE$4;!#:5=!#5x2n!#5xM!'$D$!#:j&!#Za%!#F=%w!/pv$M!$$N'!1Hf7McO2SMp!/pv$Mp!1FU/2>O1Q3^QMfQMg!/pt%!#4F%!s|/!1FU&2>QMf!th'DO2SMq!~A$[Q1;!s@,!#J='M[O!3nh'MqQ5WQM[!#H2&!#JK%!#O?$!/oc%!1GI,WQMD!#N'/7!#N'0rfa!1Gc-MD!#C$+D!0nS%M!&&X$!1Gc1X!#Pf/=!#Cj%!1@b%1SMtQ1lQMkO1SMufjQ!1Gm'XQMs!t_08!t_1v!#Od+8!1Gs$MuO1fb!#Of:8!#8+$!&%V%!#Of-v!#Of%wO!1E[/!s\+1!1Gy2XQMtQ5k!t?$!1Gy,Y!uZ&>!uZ&x!u509!u51y!u5,!s@$l!#4%+!#J>%!v=%zfc!uH;9!uH%{!uH5y!uH&{!uH6!'NE$!1H$2Y!wl&Mx!#UG/5kQMzO1O3!s?$p!t$%QMz!1H:'!ug$?!ug&|Q20Q!0U<2l!#6R2<!#6R+!#jd$!uc'!tB%!1HI01EQM|!$`8%Q5t!si&!1r7$SM}!t??MQ!0U$,M~!1HA01EQM}!s~$QM~!1HI3!%%_$EQ1i!%-Y$N0O2!{&,!3$6%N!3<}$SN2!#Zo%A!sV&!v:$!1Ha&N2QN1O3O1!0WC+!so+!1M\$SN3!so&4!vXB@!vX,?!vX6SN5!s|%!3W?+!t,$!4,K$AQ2HO2SN7!1I38N8!0X9&!u-&4QN3O3!~P$!$cc$E!s:$5O2SN9!u7+2!-}a$N:!0XN,!s3$!1IH+N!2Tm$!s1$3!#O3$N;!ux,!w+$!s<%<O2SN=Q!3W4320!#gp&SN>!th%!1I[,N=QN;!wI&C!ss&3O4O6!0Yv,!sA$N4QN9QN8!0Yv'!uF$!sB&8!1@k'_!wg,!1P/$SN!1;-$SN@!w^9A!w^,@!w^-SNAO1O1SN!tN$DQN8Q!4d<:N?!0Uw0!#30,NCf0fpQ!0|T%h!0|T+6I!tw,!1P{$SND!tw&E!#7D'NE!1J1'!3NY%!vh$!0|S,NBO2SNF!0|S-NFO1SNGO!0|SA!%'&%!#Xj+I!#Xj4K!#Xj?G!vX,!'Mc$NH!#Xj-NHO2Q!#X_4I!s\,!&~K$N!0rW&!#X_5!$o%H!t$&!3=_+2!3=_$N!165$!17t12!3<u+2!,+U$N!2ux&!0t8$N!0sG$!#Ap$!s3&SNLO!$vq/!s>&!17w72!3<{+2!'OX$N!0t'%NNO2Q1BQNN!uj0Q6rQ!sI&!17w72!3<~+2!3<~$N!#9]$SNP!w6%NP!$uY3!sI&!17w42!3=3+2!2_#$NQ!x#&!$ty/!s<'!0u;32!2sc+2!2sc$NR!t]&SQNR!$tD1!sB+TeQNT!$sx%!1&X42!1&X2!$uf+!zK%!s5'!$sx1!1&b5!sV%!1Fn%N!$b$%NU!{30!$sx%!1&l:2!1&l%N!$yY%NV!$sx6!1&l72!1&l92!1&l72!1&O%NW!s3$!$s{4!sF'XeQNX!v\&!1&o42!1&o22!1&o'!t5%!s5'!v\2!1&y5!sV%!1Fn%NY!v\&Y!sf&!v\0!1'-:2!1'-%N!1-J%N!1-J62!1'-72!1'-92!1'-72!1&i%N[!s3$!v\5!sF'\eQN\!v\&!1'142!1'122!1'1'!t5%!s5'!v\2!1';5!sV%!1Fq%N]!v\&]!1'H52!1'H:2!1'H%N!1'H%N!1'H62!1'H72!1'H92!1'H72!1''%N_!s3$!v\5!sF'`eQN`!#=n,!1BlT!2xl87Q!+E|F!3F:'O7SNa!$z{B!2qR\7UQ7S!3Fj1!s^G35Q!3GJ&!ty0b!1$y_!3j0/!tn+X!1$y&N!1$yNNc!3Gw$NdQ!3j>0!1E9Z!3Fv$3AO2SNe!0zD'f2!2pP$1!zv%!3F}$`!3F}$O2SNf!0~p-f2!2`c$N!%'=%1!1E}&i!z~%2SNh!sn'QNh!#E<%iQNgO!#>j1!1F$=!0tz$!s0$!1F,'8p+02D!1F'1:w!#Bn+j!tR/j!tR,j!#G1%!3jB$!se$!1$F~!1$F~!1$FB{!s+$H!#F'+N@!u~,@!1FD$!3n?0M2QNAO1O2g03T:SNk!s5%!3n?6N!$ox$2!s{2NGO!3n?7_Q5=QN@O1QNB!1s>$NC!#If'`QNE!#IN8B!#@2+!26q$!#IN&l!#IN$mp+02EQN8!1l?5ND!#I>2nf1fk!#I>5:!#Ox,F!#I>%!0tP$SNp!uT,p!#I>,!1lF7NmO2SNq!#I>/qO1SNr!#I>CJ!#I>1J!#I>4L!#I>?H!vH,G!vA%s!#I>/s!#I>7J!s\,I!v~+SNt!#I>^!#G{'!#I#&NM!#Hh0M!#Hh&NN!#H]1M!#H]4!#GB$BQNP!#H;4O!#H;7!#Fp%SNu!ut%Nu!#G|4Q!#G|4!#F`%!#Ge2R!#Ge:U!vY,T!w7%v!sQ%Nv!#Gb2!s?%SNweQNw!#@N%Y!#Gb4Z!#Gb2!%;e&QNU!#@D3Z!#GX4!#Fe$BQNV!#GK6[!#GK:!1fH%Nx!vM&x!#@76\!#GK7]!#GK9]!#GK7!-hf$!s0$!#@44!sC%SNyeQNy!vB&^!#GH4_!#GH2_!#GH&NY!vB4_!#G>4!#FK$BQNZ!#G16`!#G1:!1f1%Nz!vB&z!vB7a!#G17b!#G19b!#G17c!s<$!s0$!vB5!sC%SN{eQN{!vB&c!#G-4d!#G-2d!#G-&N]!vB4d!#F|4!#F1$BQN^!#Fo6e!#Fo:!1er%N|!vB&|!vB7f!#Fo7g!#Fo9g!#Fo7h!s<$!s0$!vB5!sC%SN}eQN}Q!#Fl]!#E{D!#DJa!1|%$!#D1I!#C{$!1{h,!#C{ZNeQ!#CI4xO2SN!3|{%!#C7&NiQN~O!#C+Ll!#C+'l!#C+'9p+02E!#C+16;!#<\+k!#C+,O0!#:L%EQO!#bP$!1{W&!se$!#C+~!#C+~!#C+P:~Q!#aq0!#C+$!2#O/M2QNl!#BZ$k!s0%!2#O6Nn!#C#&!sv0NrO!2#O7`Q5=QNEO1QNm!2#T$Nn!1bD'aQNp!#C#8C!#;L+!'dp$!#C#%!$+~%!y#%FQN8Q!#e=%o!#e=+SO3!1b`$j!#Br51!1Jo0G!#Bu$O4!se/5!1Gs$1EQO4!yZ&!3=N'QO6!#C5+O!#>x%!#C50!tw%7!#C5-O7O1SO8!#C5CK!#C51K!#C54M!#C59!#dX%!#6j&I!#Bv7K!vu,J!vu+SO9!#Bv_M!#Bv2O!#Bv0!#uK&QNP!#Bv1O!#Bv5uO!#8s$u!#Bv4Q!#Bv4NS!#3\%S!#Bk4R!#Bk5v!#Bk7v!#Bk:V!vN,!&8p$O:!sQ%O:!#Bk1!s?&SO;eQO;!#<3%Z!#Bk4[!#Bk2!/TG&QNV!#<33[!#Bk5x!v>&x!#Bk6\!#Bk4N!yg&NW!#;~6]!#B^7^!#B^9^!#B^7_!#B^'_!#;~4!sC%SO<eQO<!v5&_!#B^4`!#B^2`!#B^'Z!v54`!#B^5z!v5&z!#B^6a!#B^4N!%[4%N!%[47b!#BQ7c!#BQ9c!#BQ7d!#BQ'd!v55!sC%SO=eQO=!%^g+!#BQ2e!#BQ2e!#BQ'^O!%^]5!#BQ3|!v5&|!#BQ6f!#BQ4N_!v5&_!v57g!#BD7h!#BD9h!#BD7i!#BD'!%^C8fO2SO>eQO>!#?C+!s%&!3_u:~!3_j/O!1Q|$mQ!s/+!3_a47~Q!3_Q-O@!sY'!s/>!st484!st-0!st+!#DB&O!3`%1!1=|2!s+$89f2Q!5R//!sC%!s8%f3Q!3_o$!1ezd!#e;9!3^TH8!-O_,!#e8u!3]z%1!#e,N1!3]g$OAQ!3[t0!tnZ!3_,LSO3SOB!tDi!tA@O!v4O!u~&!wnM!xdC39!3^Z-!1jtr!#hy+OC!xdNOCQ3F!1jt~!1jt+2WQ!3\2'!'5P$!#Dn$8Sf!#BD&Ef5!3[p-!sG'V!sG1MO2!3[V%!sG'Wf7!sG+7!#iz$!%8%$!%iQ$7!sP,!1l3,!#L=+!$<N+OD!#L=$!1l3sm!#N2$!#N,&m!1l3/!5lE$!#NT'!&a2$p+02Dp+02!#cs$p+02N!1l9@!4f{$SOE!#HH-FQ1!1N&'1EQO!&>?%OG!uj,G!uj%OFO!#O%~!#O%~!#O%Y1EQO3!#K`$!#gd06cO2QO!zc$!#O1,!#Nd&k!s0%6!sl08`!sl4O8!sl,!1l]-aQ5=QNpO1QO2O3QO3!1lb'O4!$=lGD!#Gj+!$=C$2!$=l0:!$=l-O6!$=d-!2\g$SOH!t7HE!t7,D!t76SOI!1m=01EQOH!yw$QOI!$>$6IQ!$=u0!2Zc%O!4Fk$SOK!$9R%I!$=u6OKQOJ!$=u9!2QX%O!2A_$SOM!uP<!#k4%!u</N!sh%!$=,2OMQOL!$=,1OMQONO2SOO!#Of+!$=,$OP!$=,,!s3$!$=,+OM!$=,'OL!#vY$OQ!sg+N<O2SOR!$<z+N>!tJ%!$<g,ORQOQ!v;&K!$<g<K!s_$O!$<g-!u$$!uW'!3\9'1X!s+&!uS-p!#ny$!vf$SQOSO3SOT!sG52HO2SOUQOUO3SOV!3^i$OWO2SOX!3^X$OYO2Q8n!t9&OY!s2&!sE$!s/$TQOW!$l{%OSO!w9$!so$!s:'UO!3^8'!3]s&Q8p!tn&!1pgBOSQOUO!3]]/Q8qQ8u!s/4rQN6Q!$C'4!5}N$!3\X,OZO3SO[eQO[!1r9L2!1v]$SO\!s6+!1r92O]p+02Nfh!y/$!253$SO^!zp0Nt!zh%SO_!sk%N8QOZf1f0fj!1r4'!so&Q5<fhQ5=QO^O1QO_!#Gg$!1r9%2Ofi!$P,/N!#;I+O1SO`!tE0O9!tE'afj!1r9,2OQ5<fiQO`QOa!t-$!4}l$!s~-O!s~/!#3^8L!#3^+K!#3^2!1rR5k!t-0P!t-EM!t-,L!t-4!$n+-Sp+02T!$\8<!$X?0Lf!$Wj,p!&Yw%Ob!s;2!x3$c!$Xu1p!%xh%3oO4SOdO4SOe!s@,GO2SOf!$Z_A!+lW$!sg%!-d\02!$aFEP!$aF2P!$oJ$Oh!$aI2O!%=m,!$aI1Oi!$aI4O!,~0%!ue4!0Rl'Ok!$ad0IO2SO!0vA>p!&^h%!sd%mQ!1^R628!sG+n!t'/EO2SOo!$]A?!y<'!4\s+2M!y</!$bL+!sf+M!$b-$SOpO4O4SOqO4SOr!$bcA!tb+<!ty+s!s;,B!vS4!tn&!$bz@O!x63O!$_Q$!$c+1Ot!x3,!x~%Ot!$c+1Ou!$`8+SOvO2SOwO2SO!+d,$O4SO!++X+2FO2SOz!uX<:!uX+!/Yh3KGQ!$cX4KE!$cX7!t#56!t#+!%o/$O}!sB,HO2SO!'GnHQO2SP0O2SP1!su%P!'480!|82VQOj!vG,P!#Kt$4;!y~/DO2SP4!y~@!$dA&P!%UW,SP5!$dD+SP6O2SP7O2SP8!$dM4Ou!v31M!0pI%P9O4SP!'XI-!$pV+f1!%DTP!s812!'~71SP!%f74P!%f7&P!%f7$P=!%D8/!%R~-P!%f7&!$sX13h!s<$;zO4SP!%fJ0!|c/O}Q!xM2P2QP1!wO%P4QP:O4SP?O4SP@O4SPA!%fK<LuO1SP!/GI-PC!vQ5!%C81P=O2SP!/WB2MbO2QP!/WB3P!%fKAP!%fK'PEO!$s},!s^$PE!%S4VP9!zM,>O2SPF!yZ%P4QO{O4SPG!v^3!|#5O!#5F'SP!'$?0!#9KFQ!#4;2Q!{K&I!#9K2P!%cN,!#9K1PJ!#9K4P!#>U$O!0GO02JO2SP!$vG0OsQ3zQOdO4Q!#4N9!#8E+!$V_%O2SPM!#84,!#3a%PN!$s]C!#>&%SPOQ!#=x3!#7dG!#<t,Oh!#7Z2PP!#7Z2PP!#7Z1PQ!#3Q+O2SPRO2SPS!#7W&PTQ!#?+'Om!#7/2!x0&!tN$!&Xw%SPU!&?bDPU!#7R7!#=l$SPVQO!14}G!$Wb%P!#4s&X!%gf'!#=EAE!%f:5!#6V$K!t^+!v4,!%OP/PYO2SPZ!#6Y4PQO2SP[O2QOpO4SP\!#6K,!~x-2!%M6;P0!1kG$P]QP0!$s&%P]!u%+!tr&CO2SP^O2SP_!sM8!$sQ%P0!#FN&2QP_Q4!sz$!1dZ+!ss,!1d\-=8QP!sA&;r!#;&$1O6!%Ml'!#F`1!#5s%!#5L6!#8wB!%VJ,!+Jd+SP!5xx4Pa!#8h&a!#8h$b!#8h/!'<L-P`!#8h/!%Uz'=f!#8h,c!'<b;Oe!{O-gQP8!zL&QOlQOqO4SPdQ2UQ!#8e$e!%,`9!#8]0f!#8]DbO2SPg!#8]1PCO2QPg!#8]3b!#8]Ac!#8]'h!#8]/bO1QPh!#8]J!#81-PHQ4P!#61&PLQ!#4~0!}^5PXQPW!}8+P\O4SP!-S;+!v/-!{l>7!{l&jQP7!{E'j!{E,P6!{j&kO2SPl!sK9!{j&7!{j-l!{j$7!{j-!sq'!{h3k!t5$5Q1E!~W'!sk&SPm!#Y1%PmQPkQ5wQ!#BY+!#\I%!|=>e!u{3!#B6N!|C/3QI!,_j/SP!+T84Po!|G'o!|G%p!0p{;Pn!|G0!+A['>X!|G-q!|G0P!,_N3Oy!#;r+O{QOx!#;I%QO~QP?O!%^J@GQLt!u+%!+'C'SPsO2SPt!|QEpO2SP!+S}2PfO2QP!+S}3Pp!|QBq!|Q+!+S}/!s^$Pv!|QZPZ!|Q&SPw!|T'SPx!va3!#<Y14P!#40,!|T/t!|TFOw!|T&yQOw!|/'y!|/,O!5Ei%PzO2SP{!sK9!|T%Ow!|T-{Q4]QOw!|T/!sq&!|T3zQOvQ;rQOv!#9:/!+`50PsQ!,2`%1!'AB3!#6U-!+1J+2SP|O!%|/&!%ZK$P|O2!%1X%Pt!%1X$P}g03UF!t-+!%z6&P}QP|!%z62Tp+0!#5&+!w]CPS!w]2SP~!w`>!~94!%yi4!~B8!s>5!sY-?!#MY3!s$7SQ!,+u4Q!,+u&Q!~Q$SQ2g03VV!~Y&!#r5%!~y,Q!,+y,12!3oI$Q3!wb0!uM3!s;%RO!ta:4Q3cQQ3QQ4!tN%5O2SQ6!#=+5P!&E=&P|O2SQ7!#9r'P~O4SQ8!w8$2S!{r7SQ9!#3%/Q2O2SQ:!#3%2tO2QQ:!#3%2Q!,,+AQ!5o8'Q;!#3%-!s^$Q;O3dg03WB!~}9!uK,}O2!uH0!%9],PtQ4XQQ3Q1:QQ!5oW$Q<!~R9!t4,!v/&!sOBQ9O2!#OzSOp!#MD+?!#LR&OoQOm!{k%!sX0!#Hq3!#KG$!#GT3!#HQ7R!#L6%!#P3CR!#P32R!%Dx7Q=O!#P0:Q=!#P03!#IpBQ>O2SQ?QO!/oH$Q@Q4!0bT0POQ3zQO{O4Q!#eP?QNL!v3,Gs!#Le&QA!#P;C!#T=,!t#8!#P8@!#Sa,PI!#P82Q!,-B3Q!,-B1SQC!#P8/QDO2SQ!2Ew$!#>#$!yF&sQQE!#Dc,!u@8!y<2!%#&$Q!uU&QF!#Dr%!#T+3Q?!ya5Q!#::$O!&;e&QG!|]&!{s-!4,C6P}QP|f0O5Q!2+9=Q@QQ7Q!wa'!t%'!2'r,!t$5mQQ<Q2Sg03XSQPsQ2RQQ3QQ5!#t8%2RO2O5O4O5Q4!1G&$f2QPMQPYQPRQGiQP[g03YaSQHQ11f0O1Q11f1O1!#v5&1f2O1f1f0O!6ux$AQ4\f3f2O2!s/%!#8$%I!$<e%!sI+!$qL$!s/$0O2!sc&1f3O1!sA$!$==%SQJQQI!sB&4O1!t$$!sB&g03Z?f2!tJ%f0n20!%fj&12!s-%0i302b!u~$30i312b1!s2$!&rR$ESQKQ!uM4QJpB1130!s+$1pB1!sO$Lf0!xK$>!xT&!{5$!~I%!$B~$!6y<+g03ZcSQMQ1ZQ1Ag03\HSQN!ul%Q1:!#3x:f0!#3uFf!+|X,=!+\;3QO!#3h<O!#3hR!yV&6!v;%!u41!uu$!'p^%!ur/!sZ/!z>'SQPQ!6cg+3\eSQQQ1ZQQPO!6cl%!vf&!%ic3!%/G$SQR!$'o$p!'-<%!$QS1W!$QS5SQS!%hPG!$:G9!2-/,=W!2,ACQTQ1AQ!2,/01Z!ta0!sM$U!%gM$Wp!#ld$!sj$!&lm<5!#>C%QP!v=$O1!vJ$Q!#|n%X!sD'N!{e$!vg%!|k%!|M1V!s;&!}W+!s[%!}4%3>O3SQW!}Q&QW!sR&!|r1^D!t1%f1!|p921m!|c$!$W:%SQ!20H$AQQV!|R$2!|R'Y!/,01!#<c7T!#<cJT!#<c2T!#<c8Z!{y=Z!{yUSQ[!{o5!tL%!{r5SQ\f1!#5m'Q[QQ\O3f0i332EBpB21!&ym%g!s2%O!&z0$gQQKQ!#3w'D!vK'V!#;z%!$NI$!#3e&Q!#3`4!#<d<!#3C1!#<a2!-f<3Q!-f<1!#<^-!~|?!~y$!tw%!~o9^!~o+Q!~j&^!~j/Q!~j0QRQ!~++QTQ!|U'!v-$5!|UM!#b$$!|U'QXQ!zN4!#@=@S!z-3S!#z57Q_!vd4_!vd?SQ`!vZ2!t;&!/c#&Qa!yZ/`QQaO3!&y2$!yT:!#Q=%MO2f4f3fDf<f=fCO?ODi343sfE!sV$4ODODODi354Heqm!s:$5i362m!t&%6i372WM!s2$7i382MU!s2$8i393dWD!s3$9i3:3dSC!s3$:i3;9diet_hull!s9$;i3<3dHd!s3$<i3=3dH!s@%=i3>3dHa!s3$>i3?4S!'&V%3?i3@4C2!s4&@i3A4C15!s4%A!t8%!t'%!s|%!su%!sn'B2CH!s2$Bi3C2MI!s2$Ci3D2H!}$%!uj$E3sf!sq%!v'-!s0'!s-%QJWg03^!zN$5p+024!zS0J6QJ7!zS5:p!1#y$p!zS@!spG9p!1;=$!spAO4O6!u03!s-~!s-~!s-W!s0&!x2&i3F4RD!yM&F!s+$5i3G2m1!s2$G!s+$7!s+$8!s+$9!s+$!yc<!s+$?i3H3C!s{&!yp%@!s]F!z&%!{~%!tu+!u73!s+$5!s+$6!s+$!tkT!s+$!td%A!sVF!td?!tJ&g03`JSQbQ3SO1g03aUQ3R!$mW;4oQ!6Rq+!1oM~1AQ3RO2SQ!$yX&SQd!saAQc!1oPS!t0%eQ1BQ3!/Fa$O2SQf!'0wB!s+$!$MY%QQfeQ2eQ3R!#8B$QeQ2`!#F+'!s='SQgO2SQh!#F0-!#F}1f!/p:-f!/p71f!/p4=6h!tK+!5q\+OQ1CO3SQiO1!s9&3!'Mh&1OQ3H!tg,jO2QQgO!$pA/!sv'2^Q1XQQhQ1BQQg!s:$O!$p9,!sM'1B!t?&2!$fa&O!sy$Q1D!s]$!$pA1!vI+i!#;&&jQ!$p90!sH5gQ3!%TC2!u8+keQQk!$sNI!6%O&!$p;&fwQ!$p8,!5X6%O2Q6S!v00!5XO&!$p2$6gQ1BQ6!1-H0Q6r!6&7%!$p#/7l!u~%7l!u~3!5Y-%!$o|-fz!xr&!v+/!s;'!$ov,f{!s9$f{!v11!s=&SQleQQl!'Hl,!5L2'3beSQm!$gw&x!s+$zQ80O3Q81O3Q!sB+84Q7~O3!$hU,6!sH%82!#@b%!$hN'!$h@7!$h/02Q7N!5o60!3#b7!'JIP!$b:E9B!$b:2!#4B9!'Jk95O!2VdHB!$a\,!$dAC!s=8g03cQ!u]U9BQ!7:S-O6!tL,!#6%B!5L`%g03d5!sq'!yG$3j!#k8$5O!4{j&!uK[QQd!$gGb2~!x36!7>11!7<4$!$elSn!|/02^Q1Xf4!#Tz%!#5?-Qig03dX!s4&!#6K3f4!%P+%!}A'!#8P$8P!#7Q/!$eK$4O!%v%$Af4!~B-!s+8!$do6nf0QQhQQjf}QQgfAfBfGf^O!uc%=!#6%+!#8I$n!$aE$!$bM~!$bMKQQneO3O6i3I2E!#K5$Ii3J4S32!#CR$Ji3K2Q!s@%K!70L%dfeQ!70L$!70D%!7+n&!70L+^O2!70A$fOfNfMfLQ3T!sA&_O2fKQ!701'aO2fJ!s2&`O2fIQ2QfHfGfFfEfD!7,8%Qb!sH%g03e5O2O1!#e<'c!#e<,4ei3L1KpB013Li3M4RS!#XY$3Mi3N4R2!s4&Ni3O4R15!s4%Oi3P3R!sA&P!s+$?!s+$@!s+$A!s+$Hi3Q3SHS!s3$Qi3R3SH!sR%Ri3S3PV!s@%!s+%Ci3T3C1R!s3$Ti3U3C0!s3%Ui3V3B!s@&Vi3W3B!s@&Wi3X3PV8!s3$Xi3Y3PVH!s3$Yi3Z3PV0!s3$Zi3[3x!#dd$3[i3\3x3!s@%\i3]3x29!s3$]i3^3x2!st%^i3_3x27!s3$_i3`3x25!s3$`i3a3x23!s3$ai3b3x2!st%bi3c3x1!sZ%ci3d3x16!s3$di3e3x1!sg%ei3f3x14!s3$fi3g3x1!st%gi3h3x1!vt%hi3i3x1!u+%ii3j2x!ti%ji3k2x!t4%ki3l2x!t3%li3m2!5O#$3mi3n2!5OA$3ni3o2!5{q$3oi3p2!7F}$3pi3q2y!t-%qi3r4w!xZ'ri3s4w!xZ'si3t3w!sA&ti3u2c!s[%ui3v2c!ur%v!s+$1i3w2b!s8%wi3x2p!s>%x!s+$2i3y3RNG!s3$yi3z1Q!s1$zo").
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
