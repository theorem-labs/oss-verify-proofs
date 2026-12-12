(* HAND EDITION OF A MOVED TWIN: ONE DERIVED LITERAL CORRECTED, nothing else (owner of the edition       ).
   THE LITERAL: `SW_OFF`, an N: THE OFFSET OF THE SYMBOL `ser_win` (dsl.c's static window buffer, LOCAL, 40960 bytes)
   INSIDE LOAD SEGMENT 3 (the rw- data segment, TgtO_checksum_fuzzer_dsl_asan_segment_003): SW_OFF = (address of
   ser_win) - (base of segment 3).
   WHERE THE ORIGINAL's TWO NUMBERS WERE READ: Orig/DUA/AddrA.v (round o9's tree, as it stands in F/trial/tr3/tree):
   l.2462 `Notation d_ser_win := ([a1115])` and l.36 `Notation seg3_lo := ([a1115])`; the text's own `sw_seg3`
   checks `seg_base SEG3` by vm_compute. So SW_OFF = d_ser_win - seg3_lo (11-15 values: [a1115]).
   The patched image: d_ser_win = [a1115], the same segment base, which the twin kept.
   FOR ANOTHER IMAGE (the delivered one): take ITS AddrA's d_ser_win and seg3_lo and subtract; the text's `sw_byte`
   has the check: its step `unfold SW_OFF; lia` fails when SW_OFF is not (the address in the text) - seg3_lo (the
   twin with the patched number had no product in round o9's tree).
   THE KIND, for the moving tool's list: a literal equal to (a moved address) - (a segment base), standing in a
   Definition of its own, with the address only in a comment beside it. *)
(*        (                ),            (G2, the ASan ORIGINAL image):                             the mover's twin
            with ONE number corrected (spec                                      ): SW_OFF, ser_win's offset in
   segment 3, is the original's (the twin kept the patched image's value beside the moved address: a derived literal
   the mover did not move; 11-15 values [a1115]). r2 (         ): every such number by AddrA name.        's header (its [a1115] is the patched address): *)
(* reloc14 c19d5a95b58fa534691742abb59e62bf *)
(*         (ASan serializers,           ;                 ): SERWIN, the K_INF / K_DEF serializers' Section law on
   dsl.c's static ser_win (A_serInfA / A_serDefA,              /                form), at the composition's glob_shzA,
   GlobShzTopA.glob_shzTopA:
   - its 40960 bytes' cells: the image's .bss in segment 3 (rw-), whose data holds every one of them (checked once by
     vm_compute), so the read view and the writable view are defined there whatever the overlay holds;
   - the shadow and the ASan window of its C array's 32768 bytes: GlobShzA.glob_okA at the descriptor row
     ([a1115], 32768). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec RunConst Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_serWinTopA () := KReplay.lz_vm "##]QI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive!sKI1!sKG3!tw>t!sB<3addK!us72eq01!v529Datatypes4bool00K!sFA1I!t$;0!t$<6option!sH>4list00I45stdpp9bitvector;definitions2bv!tm/!we4N02C4ELinuxProcessSemantics?!s<2>Riscv!sE+Bsegment_read_bytes!spK<MemImageType9seg!se&69OSSVerify4zlib:api_driver6images4Asan@Asan_!tM'003C<!s_,6Proofs!sf33lib;asan_agrees4D17b3DUA3Tr22Sp<A_serWinTopA6SW_OFF!yC<6to_nat!xdB2!xd:x00!w9Z?!uj'byte_a!{4=4to_N!{R=subK!z6C1!vss8srb!u/$C4!tf&9micromega;ZifyClasses;rew_iff_revC!v`2Peano!}}@max!#4;?1!tLB5mkrel!}&<3nat!#5a=6of_n!w^54Znat5Nat2Z6inj_lt!tTEapp!sK68ZifyInst@!t8%_!zH%_eq!tb<8max_spec!zM9or!#4m>list02I!tW5:ZM!u/,!t?$!y9$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!x#@!sEB1!t5K4!sO67EnvRing3Pol!#:G>1Z03!vBN1!wbB!u&76VarMap1t!t88!sD,!xF7!sD,!x875Tauto8GFormula08I!vPC7!sQ'0C!su;5eKind!#;,<uni!t\?4kind!u~8!t|36!sJF5!sJF3!sJF4K!v8L1!yd>5PExpr!|8F3Op2!spG4!sIE!z1>!wQ$1!#92C!t}J3!sMI5!u%E3!ys<8B!w,&!sH6!}&-CZ!sT$Checker_sound!sXA=!sX0!sR6!|X&4find!#7C+N!#7C'Nat1N3ad!sC=!#9D%!#Em9x!#E,-!#C^5!#:D<4of_NC!s|77iff_sym!#:_73N2Z7inj_iff!#:^A6mkapp2!smAadd!smB3inj!#;K>7Inj_N_Z!sJDZ!sJ-!tZ/7nat_N_Z!#5}?1!vI86eq_!#4e4!sB%5False!#Md94True!#<b3!sB/!t?99!s{$_ind!#Bxe;GlobShzTopA<glob_s!s3%C9!t&T3Lib3Mem7mem_invC:!tm]5DAImg5psegs!v@83and01!ttZ4Step8rw_cellsI!skY5Cells4cell00K!sje5C;!x=a7ShadowA3shz!y1c3D6A8Callee6a8!sL$win!#J%t!wI&!t}h!{1&A8!{-$okA!|-r:gs_tabTopA!#718or!#OR3!#;z,prod!#H1>!sF$1!t$<!#Kw+5Lists4List2In!vYp>ASAN_GLOBALS_A!#@nE7!#4R73not!tgp;relro_globA".
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

#[local] Abbreviation SEG3 := Tgt_checksum_fuzzer_dsl_asan_segment_003.

(** ser_win lies at this offset of segment 3. r2 (         ,                  , declines_a1): the derived literal
    (11-15: the 11-15 address of ser_win minus segment 3's base) written as d_ser_win - seg3_lo of the r2 pin's AddrA *)
Definition SW_OFF : N := Z.to_N (AddrA.d_ser_win - AddrA.seg3_lo).

(** every byte of ser_win's 40960 is in segment 3's data.     (         ): the match through a helper with a variable
    scrutinee (the same bool, definitionally): a `match` written on the closed read made the elaborator reduce the whole
    40960-byte read (23.4 s;                       ), vm_compute does it in 0.7 s *)
Definition sw_is_some {A : Type} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition sw_bytes_ok : bool := sw_is_some (segment_read_bytes (seg_bytes SEG3) SW_OFF (Z.to_nat 40960)).

Lemma sw_bytes_ok_true : sw_bytes_ok = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sw_seg3 : seg_readable SEG3 = true /\ seg_writable SEG3 = true /\ seg_base SEG3 = Z.to_N AddrA.seg3_lo.
Proof. vm_compute. auto. Qed.

Lemma srb_byte : forall bs n off L, segment_read_bytes bs off n = Some L ->
  forall i, (i < n)%nat -> exists b, segment_byte_at bs (off + N.of_nat i) = Some b.
Proof.
  intros bs n. induction n as [|n IH]; intros off L H i Hi; [lia|].
  cbn [segment_read_bytes] in H.
  destruct (segment_byte_at bs off) as [b|] eqn:E; [|discriminate].
  destruct (segment_read_bytes bs (off + 1) n) as [r|] eqn:E2; [|discriminate].
  destruct i as [|i].
  - exists b. rewrite N.add_0_r. exact E.
  - destruct (IH (off + 1)%N r E2 i ltac:(lia)) as (b' & Hb').
    exists b'. replace (off + N.of_nat (S i))%N with (off + 1 + N.of_nat i)%N by lia. exact Hb'.
Qed.

Lemma sw_byte : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 ->
  exists b, segment_byte_at (seg_bytes SEG3) (Z.to_N (x - AddrA.seg3_lo)) = Some b.
Proof.
  ltac2:(KReplay.run1z (kr_t_A_serWinTopA ()) [] "##t0p%1p%2p'2g0000S10g000NS11g000iS12g001ES13g001cS14Q!s%-g002HS15!s:-5!s+-!s/%!sD/!s;&g002mS16O1O1S17O1!s$KS18f0O2g003RS19f0g003nS1:Q18Q13!t84!s%;!tb%6!t=E;O2S1<O2!tB$4KS1=g004eS1>g005ES1?O2S1@g005eS1AQ!s>$6?S1Bg006aS1Cg007Ag007d!tN-!up&D!t5'EO1S1F!sd%8Bg009LS1Gg00:KS1HO1g00;DS1Ig00<[S1JQ1;O1S1KO3S1LQ1?g00=;S1Mi201xi211ln10112000021012100Q1?O3S1NdQ1NQ1LQ1BQ1FO1S1OQ1=Q1Of0O2Q1AQ1OQ1Lf0O3S1P!sK%Q1P!s?$>!s5'>f1Q1?Q1M!t4:g00=[S1QQ1E!s%$A!s_$!u[$Rg00>5S1SQ1GQ!uQ&?<S1Tg00?ZS1Uf!x7M!z62!y^HS1VO2O1!x>$@7S1WQ1Ef0O2S1XO3i221bpB0122O2S1Yi231TpB1123i241E!s1$4f1!u{$!vH&Q1WQ1Ff0O2O3!vD'?!u|'@Y!u]'Q1KQ1If2f1Q1JQ!u]%8O2S1ZO1S1[g00B2S1\g00B]S1]Q1[Q1KO2Q19g00C5S1^g00CRS1_Q1ZO2S1`Q1^Q1_Q!za%a!uG$D0S1bg00DUS1cQ10Q1]g00E4S1d!so%ET!t#$`g00F6S1e!sJ$!sP%0!tf$0f0!uv$0Q1d!s:$^Q1_f0O2!s<%S1fg00F[S1gQ1Z!s%$=!sM$ZO2O<!uZ$aQ!s}DfQ1gQ1;!s%$!se%;O2O<O<g00GHS1h!uN'g00GjS1iQ11Q19!ud,j!w/$0!t;$;O3O2!sG$2!sw$_O2S1k!sG-_O3O2O2!s2$0Q!t'&Uf:!wF&lO2Q!t00l!{m&!us&!s7$S1mQ1l!t8/l!t8$!sO'm!t5-!s[%Uf;!t/$O2Q10p-!s%0!v7'0g00HDS1ng00HdS1og00IPS1pg00J<S1q!sI%JeS1r!s1%KNS1sQ!s%$g00KmS1t!{;%uO1S1vO2S1wQ!s^'LLS1x!s1%M5!s-&VS1y!#4,$2S1zQ!s~$Q1uO2S1{O3S1|!s9'tO2S1}O3O3S1~g00N4S20O2Q1nQ1oQ1p!t4%Q!t='Q1|!s/'!sf%sQ!ti$2Q!sk%O3S21Q2!#7b$N`S22Q1oO1O3O3Q1C!s2$g00O@S23!tx%O^S24Q10f2O2f1Q!s2%3O2S25O4g00P<S26Q10!s^$PZS27g00Q>S28!s;'QiS29g00RHS2:Q2:g00RhS2;g00SHS2<Q!sQ&Q29Q!sG$Q!sB%lS2=!sB:TPS2>!sB7f5O6g00U4S2?!sb:UXS2@!uR%VCS2!yN%6O2S2Bg00VfS2Cg00WMS2DQ10Q!sG&5!ws'2Eg00X0S2F!s>$8O2S2GO3!v&$XSS2HO7O7Q!u09Q!u':6O6S2IQ!u%9Q!t|$Q2BQ2CQ!tD&_O2S2JO4Q!t=%O7g00Y3S2KQ2:O1Q27!so9!w18!tzR7O6S2L!tzB!vR%4!vR+M!u2-;O2S2N!u2+!tM<!t/@Ng00YUS2OQ!u}+!u#;8O6S2P!t9%!v>B!v#P9O6S2Q!tvBEg00Z<S2Rg00ZcS2S!s<$GQ2NO3!uy-!tf'!xoCRQ2M!s]'8O8O8g00[F!s[,!vz$Tg00[hf0f2Q1@Q!#AB&\Zf!}z$Q1?O3dg00]!ya&f1O3O4S2Ui254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#:=$9i2:4__x3!s4$:i2;4__p!sP%;i2<4__p!sP%<i2=4__p!sP%=i2>4__p4!s4$>i2?4__p5!s4$?!#7b:!#9'$f!#>2$0f0Q1Uf2!#8A$!#8u$f4!sA,!#8k'!sZ$6!s?&2!#:\-kf7!sI%1f9Q19f4Q!#EN$Q19f3f4O2pB1000!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0Q12Q18f=!#:X&f3!tj$Q1j!s@$Uf=!#3a%V!#:}%9Q1_Q2VO2f=f3f1f2f4f<O;i2@7__arith!w\$@i2A2z1!s2$Ai2B2H!s2%Bi2C2z0!s2$Ci2D2H!s2%DO4O7Q!#DO/RQ!#DB/]eS2WQ1Ig00^BS2X!#Al%9!w$%1O1!v:%XO3!#C6&!su=Q!sp$Q!sk&l!sd6!sb>1T!#=c%!#Df%!tB0f0!t>EUf<!u'5g00^b!tAA>!tA$S2YO1S2Z!tG0f1Q1\Q1Ag00_<S2[!t?$TQ1UQ18!s\&\O1S2]!tR&2VO1S2^O1S2_O2S2`!t1&=!sS&aO1S2b!#F>%0Q1:!#@T%2\O2S2c!s4'!sR$dO2S2e!s9'aO2S2fO3Q1bQ2[!sc$AQ2[!x1$_ZS2g!sy%O1Q2[Q2[g00`8!t4&2gf1O1Q2gf0O1!tJ%2[f1f0!v<$`U!s1$2O3i2E1y!un$E!#Dr%2`Q2eg00a6!s|%!tH'!s%$2WQ2g!s%&1:g00a\Q2]Q2c!#En%!sR,T!#En-2gQ1f!s@'A!#=>$b=S2h!sW%g00b`Q1T!tz$4!ut'h!sW%g00cDS2if0O4O2O3f0!#FV&!sM0Q2iQ1_!sI$2!sG=3!t1%!sKAy!sK,i2F1zi2G1pn0112F0003001012G!s'$!uV%S2jQ2\Q2\!sz&2\O2O<Q2_Q2d!v7$c!v7,2XQ1d!v/$!v=+g00chQ2^!sT'!#IUD2VQ2V!t;'V!#IU$OBQ2bQ2f!wPG2jQ2aQ2a!si'a!si%!#I6%2aO!#I+0!s7%!yn%fQ2a!#Hy,2a!#Hy-2f!#Hy22YO2!tT$!#J8&?!#5Z%k!t23kO!#J802kO2S2lQ2k!t=/k!t=0l!#J85@!#J8+!uF'\!t:3!}0$m!sl'cQ2\!t2/\!#Bj%n!sG,!t5+2c!#K84!#:W00!#I<3x!s+$z!#I3,vO1S2oO2S2pO3!sM4w!s:,{!#IX%S2qO3Q!#JB62pQ1~!sB:!t?+2o!#C9$rQ21!sR;!tM'2r!tM+2pQ2qO3!sX'!#Ju,!#Jy-Q23!sS$!s+%4Q10f4O2f2g00dEQ1!|Z$f1Q25O4Q!#Jt%!#FKi!#H+H!#Ih$G!#F%&VO2S2sO3S2t!#F-atQ!#F%0L!#EfG!uYQP!tRBM!uY-!|K%DO2S2uQ2GO3S2v!uYbv!uY2!tZF!#L0-!v'r!#HgC!v'-uQ!xS%w!uxbwQ!#KVF:O6!#KS^!tP@G!tP$u!tPB;O6!#K;KS!|+'MO3!vQ$E!#KF/O8Q2TQ2U!#JR$!#JF$!#J=$pB0128!s+$9!s+$:i2H4__x!#IS$H!s+$;!s+$<!s+$=!s+$>!s+$?i2I4__p6!s4$I!#6CBi!#I\0!#7I+2nf5!#If,7!sI&2Q1Uf4!#9T%x!#7v-x!#9&,f2!#JN29!s?&4Q1Uf5!~~&y!sf/y!sf$f:!#J`%!#I]%6O2f<!#:%'1:f4f5O2f6O3!#Jj7!#Jp<H!#Jv@!s+$If0Q19fDQ1!tA+f5!#J|%!#_?$UfD!#Gl$2!s80!#;Q%!sW$1!sW%2mfDf5!#K7'6fCO>!#K-&J2z2!s2$Ji2K2H!s2%K!#K@$!#K:$!#K4$!#K-&!#E-$!#Ha&_O2Q2bO3S2zeQ2zg00dcS2{!sH-!#I'&>!#I',Q2[!to$!#Ht-!#jM$WQ1Ef3!#E}$L1n!yN$Lf1Q2Zf0O6i2M1H!tW$MO4i2N2H!#h+$N!s+$2!#F`$n201100!#C:$!#jl%i2O1e!s_$O!sQ$!#In$4i2P1L!s1$Pf0O1!tb$OQ1LQ2KQ1F!#Gl&1>Q1MQ1?O3Q2{!s4'>Q1>p-0f0g00e?S2|g00e\n01122000!tD$!t$$Og00f8Q1?f0O6Q!sN$fTQ1Y!#g'$212M!t`1Q1o!#lt$Q01021112101!#UJ$!sU$4!s+$Q!s+$3i2R2Hx!sa$R!s+$0o").
Qed.

Lemma sw_find : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> find_segment psegs x 1 = Some SEG3.
Proof.
  intros x Hx. rewrite p_find_segment_1 by lia.
  replace (AddrA.img_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg1_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg1_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg2_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg2_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.seg3_lo) with false by (symmetry; apply Z.leb_gt; lia).
  replace (AddrA.seg3_lo <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x + 1 <=? AddrA.img_hi) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

(** the read view: the segment's byte when the overlay holds none *)
Lemma sw_rom : forall x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> exists b, seg_rom psegs (Mem.wa x) = Some b.
Proof.
  intros x Hx. pose proof sw_seg3 as (R & _ & B).
  destruct (sw_byte x Hx) as (b & Hb). exists b.
  unfold seg_rom, memory_read. rewrite Mem.wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (sw_find x Hx). cbv beta iota zeta. rewrite R, B. change (N.to_nat 1) with 1%nat.
  cbn [segment_read_bytes]. rewrite Hb. reflexivity.
Qed.

(** the writable view *)
Lemma sw_wview : forall (m : word -> option byte) x, AddrA.d_ser_win <= x < AddrA.d_ser_win + 40960 -> wview psegs m (Mem.wa x) <> None.
Proof.
  intros m x Hx. pose proof sw_seg3 as (_ & W & B).
  unfold wview. destruct (m (Mem.wa x)); [discriminate|].
  rewrite Mem.wa_unsigned by lia. rewrite (sw_find x Hx). cbv beta iota zeta. rewrite W, B.
  destruct (sw_byte x Hx) as (b & Hb). rewrite Hb. discriminate.
Qed.

(** ser_win's 40960 bytes as one cell, whatever the memory *)
Lemma sw_cells : forall (m : word -> option byte),
  exists jw, Step.rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 40960) jw].
Proof.
  intros m.
  set (f := fun i : nat => match Mem.mrd psegs m (Mem.wa (AddrA.d_ser_win + Z.of_nat i)) with
                           | Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat 40960))).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [|exact I]. rewrite length_map, length_seq. reflexivity.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    split; [lia|]. split; [rewrite length_map, length_seq; lia|].
    intros i Hi. rewrite length_map, length_seq in Hi.
    rewrite nth_error_map, (nth_error_nth' _ 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn [option_map]. unfold f. rewrite Nat.add_0_l.
    destruct (Mem.mrd psegs m (Mem.wa (AddrA.d_ser_win + Z.of_nat i))) as [b|] eqn:E; [reflexivity|].
    exfalso. unfold Mem.mrd in E. destruct (m (Mem.wa (AddrA.d_ser_win + Z.of_nat i))); [discriminate|].
    destruct (sw_rom (AddrA.d_ser_win + Z.of_nat i) ltac:(lia)) as (b & Hb). rewrite Hb in E. discriminate.
  - cbn [cells_size csize]. rewrite Nat.add_0_r.
    split; [lia|]. split; [lia|]. intros i Hi. apply sw_wview. lia.
Qed.

Section SerWin.
  Context {rc : runConstT}.

  (** SERWIN at glob_shzTopA (mem_inv is not needed: the cells hold at any memory) *)
  Lemma serwin_TopA : forall m, GlobShzTopA.glob_shzTopA m -> Mem.mem_inv psegs m ->
    (exists jw, Step.rw_cells psegs m AddrA.d_ser_win [CB (Z.to_nat 40960) jw]) /\ shz psegs m AddrA.d_ser_win 32768
    /\ Callee6a.asan_win m AddrA.d_ser_win 32768.
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_serWinTopA ()) [] "#%hUp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g007AS10g007dS11g001cS12Q!s%1g002mS13O1O1S14O1S15O1S16O1S17O1S18O1O1g006?Q10Q11Q15!sS%9O1pB1000g00g3f0!sL$hOg00iRS1:f1O2g00jZg00=[g006aS1;Q19O1S1<Q1<g00k5Q1:f3g001ES1=!tj6HS1>!s:->!s+-!s/%>!s[2!s8$!uE&?O1S1@O1S1AO1S1BO1!s$/S1C!s1,D!sB3Eg00HDS1Fg00l:S1Gg00m>g00<[Q!tx4!s%=!tm%!t^&HO1S1IO1S1JO1S1KO1S1LO1S1M!tL1!s$%f0!v_$N`S1NQ1GO1O3O4i202jwpB012!sE%0NS1Og00nBQ1:f2Q1E!tmC8O1S1PO1S1QO1S1RO1S1SO1S1TO1S1U!uy,VO4g00oN!s|&VO3O2g010df2O1g012=!s@'g013Sf2!xa%14mS1Wg005eS1Xg015Gg0000S1YQ1YO2S1Zg015gS1[Q!s9$!vnF!xf+!zV$\O1S1]O1S1^O1S1_O1S1`!v_5!s~$!s`+!w>$a!sB&4S1bQ!tN,!uT$4S1cO3g00GjS1dQ1XQ1ZQ!trE>Q1`O1S1eO1S1f!tP6!xd$gO4S1hQ1cO3S1iQ!t-H>Q!sv8>Q!{:%jO1S1kO4S1l!s~&m!s~L>Q1e!t%1!t',!|D$nO1S1oO4S1p!t'&qQ!v3N!t4%!w_$rO1S1s!t;82Q1nO!z%$tO4S1u!t8&v!t8L>Q!t$:>Q!xY%S1wO4S1x!t$&y!v?L!s+%!u2$z!t05!x<${!s{&|!t}OzO1S1}!sv8~!sv%20!tsL!sn4kO4S21!sn&2!ucO!s2+^O1S23O1S24!t+1O!w|->Q15O1S2!s'$6O1S27O4S28!tH&9!yAO>Q24O1S2:!t;8>Q1JO1O1S2;O4S2<!t0&=!{PN!t$:AO1S2>O4S2?!s{&@!vOR>Q!vG%A!t-3O1Q!v/%B!t$&C!v/R!tj$D!u,8>!s%-!#9M$2EO1S2FO1S2GO1S2HO4S2I!tH&J!z[N!t@6!v?%K!ss&L!~aR!t&-1\O1S2MO1S2NO1S2OO1S2PO1S2Q!u]87O1S2RO4S2S!tK&T!u@O!s{9!vW+!z/$UO1S2VO!va$WO4S2X!t8&Y!#3+P!u=%Z!t@4!vZ%[!s{&\!zpO!ss6!v&$]!ss&^!zhU!w7$_!s~3O1Q!ur%`!t$&a!zhR_O1S2b!s{4!w4,HO1S2cO1S2dO1S2eO4S2f!t;&g!xAO!t35!{P%!#<C%2i!z[U>Q!zK%jO1S2kO1S2l!u@82Q!|m%mO1S2nO4S2o!tC&p!u8O!t';1j!s5$4S2q!s}&r!z@Rk!t$3!wI,2Q!wD%s!t2't!t2&u!vNR>Q!vF%v!t::]!t,%w!t,&x!y_RvO1S2yO1S2z!t'5!#59${O4S2|!t-&}!vAK!sv713!t{%!#<a%30!x5OyO!uu4kO4S3!#<f%32!#5|W>Q2MO1S33O1S34O1S35O1S36!t;427O4S37!t;&8!#3]M!ss6!sQ+!w$$39O1O1S3:O4S3;!t0&<!zJQ35!t33!~m/2!uK$=!s=$4S3>!t2&?!#4~S!vA%@O1S3!#<m3Q!u7%!#<k%3C!vAOA!u28KO1S3DO4S3E!s{&F!yHN1>Q3@!s~3O1Q!sx%G!sx&H!uzR!u}%!yE$IO1S3JO1S3K!u58>Q39O1S3LO1S3MO4S3N!tC&O!v:O!t'9I!x9%P!sx&Q!~VQ!u,%R!t$42>O4S3!#>:%3!#>:N3RO1S3U!tx6?O1S3VO4S3W!s~&X!uuK!sv82Q2UO1S3Y!ux%Z!s{&[!{3U!x/$\!t11!t5$2;O4S3!#>5%3^!vzR!sx$S3_!u26!|M$`O4S3a!t'&b!v&L!sv7>Q1!|I$S3cO4S3d!s{&e!#5bW!s%$26O1S3fO1S3gO1S3hO1S3iO1S3jO1!tP82d!s5$4S3k!tM&l!{EO!s}92Q3YO1S3mO1S3nO4S3!#>:%3p!~aRi!t-3!}T,!t0$qO1S3rO4S3s!t0&t!y`U!vD$uO1S3!#=>3!|b&!#=7%3x!v:O!ss6{O4S3y!ss&z!zXR!tp${!s{4!|d&GO!y`$|O4S3}!t0&~!t}O!t$5!zU$40!ss%41!x%O!u'+gO1S42O1S43!t-3!#9k&44!t0&5!v/Q43O1S4!#=68!#Gn$nO1S47O1O1S48O4S49!t8&:!v7N!t093f!|D$4!#>0%4!#>0L!#>3&!v4%=!t'3!u7&6O1S4>O4S4!#Sp%4@!v<R=O1S4!#=~5MO4S4!#=~%4!#SkL>Q!ss62nO4S4D!ss&E!#4gW>!vj$S4FO1S4GO1S4HO1S4I!t;5RO4S4J!t;&K!u0O!ss51kO4S4L!ss&M!vzR!tp$N!tp5!ww$O!s{&P!tpO!ss51=Q1BO1S4QO4S4R!s{&S!#55S!vr%TO1S4U!u$5!vr$V!t'&W!{}OU!u$8JO1S4XO4S4Y!s{&Z!u$O>Q4T!s~3O1Q!}t%!#Um%4\!y~U>Q!yv%]O1S4^O1S4_O1S4!#iw1Q3`O4S4!#=t%4!#=tK!sn4!ux%c!sn&d!vuO!#Vm3!#Fq$4e!ss&f!#7,N>Q4^O1O1S4g!tp3!zi$!#U^%4!#j{K!sn41=Q47O1S4jO4S4!#?&%4l!zdU!w`$m!t+1!t0%wO4S4n!t$&o!}`RmO1S4p!s{:!#V9%4r!wgO!ss5!~U%!#?g%4!#?gR!s8-26O1S4uO1S4vO1S4wO1S4xO1S4!#SF4!zi%z!tC&{!#3rNyO1S4|!sv8!#>x%4!#>xK!sn4!}a$5!#>s%51!zlRx!st1O1!#@o+!#F#&52!t&&3!y{UwO1S5!#kj:>!#A{%O4S55!t2&6!z,Q54O1S57!t,82Q3LO1S58!t0%!#?q%5!#?qN!t$7gO4S5!#?l%5<!#5pWvO1S5=O1S5>O1S5?O1S5!#T&1!y5%5A!t6&B!u'K!sn41tO4S5C!sn&D!usO?O!us33VO4S5!#V]%5F!wrR>O1O1S5G!tp3=!#xz$5HO4S5!#m&%5J!uhL!sv32;O4S5!#l}%5!#l}R>Q!w`%MO1S5NO1S5O!t~52UO1S5PO4S5Q!t6&R!t~L!sv3!sn%!#VD%5!#VDN5!#AH5!us$U!ss&V!}hO>Q!uk%W!s{41=Q2sO1S5XO4S5!#?N%5Z!ybO!s{81>!}Y$!}V%!#?S%5\!#4pN!s2-4uO!yu$]O1S5!#<s$5!#U[2!yy%!#m]%5a!wyL!#VK52cO1S5bO4S5!#?]%5d!{vR!ts&!$$r1Q!s{%!#n=%5g!tsL!sn33:O4S5!#?X%5i!xyO!sw%!vh$!#Vo3!#4J'!#?b%5l!umR!sx71=Q1S!xv%m!s}&n!s}Q!s+,2Q3!#OK5!t90U!t9%!#Xs%5p!t9X!s/$3mO1S5qO!x8$r!t?<PO1S5sO4S5!#o@%5u!|LN!|R&!t,=2Q2VO1S5vO1S5wO4S5!$+{%5y!|\X!s5$!uQ%zO1S5{O1S5|O1S5}!tP62eO4S5!#ne%60!x}R}O1S6!s{54jO4S6!#?a%63!u=N!ss7XO4S6!#XE%6!#XEO!ts%|O1S66O1S6!#>P5kO4S6!$,,%69!txO7!tx::!ss&;!vjQ!tp%<!tp5=!y6%6=O4S6!#o6%6?!txO!s{53MO4S6@!ss&A!vrR!vu%{O1S6BO1S6CO1S6!$'a43nO4S6!#?W%6F!|BN!ss6!wo%!#o1%6!#o1O>Q!tp%!#W~5tO4S6!#Xs%6K!tpO!ss53rO4S6!#Xs%6M!}rR>Q!vj%!#>T3!#8[&6!#Xx%6P!ynRNO1S6!$-,45!zk$!#Xx%6S!yfOQ!tp:T!ss&U!yfU!yi%zO1S6!{S$WO1S6XO1S6Y!u0:!#os%6[!u0O!ss52!zc$\!ss&]!vzR!tp$^!s{41=Q1aO1S6_O4S6!#@A%6a!txO!s{52eO4S6b!ss&c!txQ1>Q6WO1O1S6d!t$45wO4S6!#Y&%6f!{mO!ss5!#4V$g!ss&h!}_O!us+!xq$iO1S6jO1S6!$,S3!#4n%!$E+%6!$E+N!ss7!xq$!#Y&%6o!}oO>Q6!#AH7kO4S6!$En%6!$EnT!ur%rO1S6!$Dl5tO4S6!#?q%6u!ykO!ss5!#4c$v!ss&w!#6UQ!tp$!#W+3!~l&!#qp%6z!wdO!ss5!~L%!$FI%6|!yfU!s%'3!#Co$6}O1S6~O1S70O1S71!u597!#@L%7!#Y/L>Q!ss6!u5$7!#@L%75!w#Q70O!sx52nO4S76!sx&7!v/R>Q!ur%8!t$63|O4S7!#Yb%7:!#3hP78O1S7;!s{:!$G=%7!$G=N!ss61=!$Ut$7>O4S7!#rK%7@!}iO!u}+}O1O1S7!$GB6!t,%!#rU%7C!w{R!sx71=Q1TO1O4S7!#r_%7E!s}Q!s5,>!{1'7FO1S7G!t=5O1Q5sO4S7H!t:&I!x:Q1>Q!s}%S7J!t$4!z>%!#ZA%7!#ZAL>Q!ss6!|,%M!ss&N!#6$Q!s|%F!tx%!#Z91O!~%,!$2X%7!$2XQ!sx81=Q1R!x7%!#Ar%7S!u+R!#4K,5vO1S7TO1S7!#s$3!t?-Q!t?%!#t$%7W!{VW!t/@!sZ-!#Rn$!s$&4S7!$K:%7!$K:L!s%17T!tF9!tH/2!#o1%S7ZO4S7!#\<%7\!ztR!s2-!vw%]O1S7^O1S7_!tO>58!tJ%`O4S7!#t}%7b!#6VS7_O1S7c!t56!uL%!$3x%7e!x+O>Q!sx81=!vv%4S7!#\Z%7g!y'X!v;$hO1S7!$2[66=O4S7j!t0&k!|MR!sx7!w'%!#C?%7m!w'Uh!s{5!w$+!#CI%7o!#3MT!t'%]O!xw$pO1S7qO1S7!#ZT3!#^}$7!#tm%7!#tmL>Q!ss64>O4S7!$b4%7v!v~R!tp$wO1S7!#Al1!#bd$7!#B_%7!#B_K!sn41!$KO'7!#B_%7!$b&N!tk%}!tk8!#\`%8!$b&K!sn41oO4S8!$LB%8!$LBR>Q!xU$83O1S84O1S85!tv78!#BF%8!#BFK!sn44XO4S8!#\Q%89!yHN8!#v{3!uk&!#\Q%8!#\QQ!uc%!#[T46_O4S8=!s{&>!xPN!ss6!|/$8!#By%8!$c8L!s%+2!s+-!s%%!#My,S8!#B<5!s?%B!t#$M!zm$8!#v2%8D!#3hN!s+'8AO1S8E!s}%F!t83!$1}$8!#\y%8H!x?O!ss;!#v7%8J!#5gS8EO1S8KO1S8L!t':!#B<%8N!txO!ss51=Q1L!v|%!#\y%8P!xLXC!t%3!t/&!yP%!#w:%8R!zELD!tw6!#4d$8!#w?%8!#w?-!#rP%8U!w2R!y=4!s/,!$}N1O1S8VO1S8WO1S8X!sC3!to/!#w6$!}$O!su54QO4S8Z!spN!{O+!to$[!to85O1S8\O4S8]!trT[O1S8!#]X1Q!ss%_!tuP!sk:`!t`Q!st+V!st1!sz0!#D#$g00e?S8bO2!s$,S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2S8pO2S8qO2S8rO2S8sO2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2Q1WQ1iQ:h!s/$mQ:g!s/$qQ:f!s/$vQ:e!s/$yQ:d!s/$|Q:cQ1WQ20Q:b!s/$2Q:a!s/$9Q:`!s/$=Q:_!s/$@Q:^!s/$CQ:]!s/$JQ:\!s/$LQ:[!s/$TQ:Z!s/$YQ:Y!s/$\Q:X!s/$^Q:W!s/$aQ:V!s/$gQ:U!s/$iQ:T!s/$pQ:S!s/$rQ:R!s/$uQ:Q!s/$xQ:P!s/$}Q:OQ1WQ30Q:N!s/$2Q:M!s/$8Q:L!s/$<Q:K!s/$?Q:J!s/$CQ:I!s/$FQ:H!s/$HQ:G!s/$OQ:F!s/$QQ:E!s/$TQ:D!s/$XQ:C!s/$[Q:B!s/$^Q:A!s/$bQ:@!s/$eQ:?!s/$lQ:>!s/$pQ:=!s/$tQ:<!s/$xQ:;!s/$zQ::!s/$~Q:9Q1WQ41Q:8!s/$5Q:7!s/$:Q:6!s/$<Q:5!s/$@Q:4!s/$CQ:3!s/$EQ:!x]$4KQ:1!s/$MQ:0!s/$PQ9~!s/$SQ9}!s/$WQ9|!s/$ZQ9{!s/$\Q9z!s/$bQ9y!s/$dQ9x!s/$fQ9w!s/$iQ9v!s/$lQ9u!s/$oQ9t!s/$rQ9s!s/$tQ9r!s/${Q9q!s/$~Q9pQ1WQ51Q9o!s/$3Q9n!s/$6Q9m!s/$:Q9l!s/$<Q9k!s/$BQ9j!s/$DQ9i!s/$FQ9!{,$5JQ9!{,$5LQ9!{,$5RQ9!{,$5TQ9!{,$5VQ9!{,$5ZQ9!{,$5\Q9!{,$5aQ9!{,$5dQ9!{,$5gQ9!{,$5iQ9!{,$5lQ9!{,$5nQ9!{,$5pQ9!{,$5uQ9!{,$5yQ9!{,$60Q9!{,$63Q9!{,$65Q9!{,$69Q9!{,$6;Q9!{,$6?Q9!{,$6AQ9!{,$6FQ9!{,$6HQ9!{,$6KQ9!{,$6MQ9!{,$6PQ9!{,$6SQ9!{,$6UQ9!{,$6[Q9!{,$6]Q9!{,$6aQ9!{,$6cQ9!{,$6fQ9!{,$6hQ9!{,$6mQ9!{,$6oQ9!{,$6qQ9!{,$6uQ9!{,$6wQ9!{,$6zQ9!{,$6|Q9!{,$73Q9!{,$75Q9!{,$77Q9!{,$7:Q9!{,$7=Q9!{,$7@Q9!{,$7CQ9!{,$7EQ9!{,$7IQ9!{,$7LQ9!{,$7NQ9!{,$7QQ9!{,$7SQ9!{,$7WQ8!{,$7YQ8!{,$7\Q8!{,$7bQ8!{,$7eQ8!{,$7gQ8!{,$7kQ8!{,$7mQ8!{,$7oQ8!{,$7tQ8!{,$7vQ8!{,$7zQ8!{,$7|Q8!{,$80Q8!{,$82Q8!{,$87Q8!{,$89Q8!{,$8;Q8!{,$8>Q8!{,$8@Q8!{,$8DQ8!{,$8HQ8!{,$8JQ8!{,$8NQ8!{,$8PQ8!{,$8RQ8!{,$8TQ8dg016GQ8UQ8cg004KS:i!#G^$O2O3!s$~!s$~!s$~!s$Zg016aS:j!#KX&F!s/$b!s/'h!s/'l!s/'p!s/'u!s/'x!s/'{!s/'~!s/&21!s/'8!s/'<!s/'?!s/'B!s/'I!s/'K!s/'S!s/'X!s/'[!s/']!s/'`!s/'f!s/'!u&'2o!s/'q!s/'t!s/'w!s/'|!s/'!u&'3!u&'37!s/';!s/'>!s/'!u&'3E!s/'G!s/'N!s/'P!s/'!u<'3W!s/'Z!s/'!u<'3a!s/'d!s/'k!s/'!u<'3s!s/'!u3'3y!s/'}!s/&40!s/'4!s/'9!s/'!u<'4!w@'4!u<'4D!s/'J!s/'L!s/'O!s/'R!s/'V!s/'Y!s/'!w['4!u<'4!y_'4e!s/'!w['4!uN'4n!s/'!wd'4!uW'4z!s/'!uN'5!uN'52!s/'5!s/'!uW'5!uW'5A!s/'C!s/'!wm'5!yz'5!yz'5Q!s/'!wm'5U!s/'!uW'5!uW'5!z''5!uW'5!z4'5!uW'5!uW'5m!s/'!x0'5!z='5!|A'5!z4'6!uN'6!x#'6!|A'6:!s/'!z='6@!s/'!uN'6!z='6!x0'6!x0'6!x0'6!x0'6T!s/'!zF'6\!s/'!uW'6!~`'6!x0'6g!s/'!~i'6!x0'6!~r'6!uW'6v!s/'!za'6!~{'7!u`'7!u`'76!s/'!x9'7!#3+&7!zj'7!zj'7!zj'7H!s/'!x9'7M!s/'!}1'7!ui'7!zs'7!#3P&7!xB'7!zs'7!}1'7!xB'7j!s/'!ui'7!ui'7!zj'7!#5]&7!u`'7!u`+!xK'8!#3Y&8!u`'8!xK'8!xK'8=!s/'!ui'8!z|'8!xK'8!z|'8!u`'8!xK'8!{,'8!{,'!#7s'8!{,'8!x]'8!#3}&8_!s/'!xf'8aQ1NQ1ZO1!#91D!s$~!s$~!s$~!s$HeQ!#<[&g0178O3ep-0Q1Ng00HdS:kO1Q1;Q:kO1g00dEQ1Y!s0$P<!s0&18Tg00Q>S:l!sB'QiS:mg00RHS:nQ:ng00RhS:og00SlQ!sN&Q:mQ!sD$Q!s?$TP!s?7f2O6g00U4!s\:UXQ1Yg00X0S:pQ1YQ1EO2g00Z<Q!s6&!#eK<8!%5'3O1S:qO2O4g00XSO7O7!tL$[F!tL,o!t,$[hf0f2Q:ig004eS:rg005ES:sO2Q1XQ!s6$\Zf0f2O2Q:sO3dg00]F!tz%CRf!%`^%14__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__p1pB0124!wj$Of0g003RQ1EQ!u/$2Q8b!%eo$pB1124!sF$0iQ8B!v7$O1i257__arith!s|$5g0198g019QQ1EO1O1eO6O4i262_H!t8$6i271G!s1$7i281m!s1$8o").
Qed.
End SerWin.
