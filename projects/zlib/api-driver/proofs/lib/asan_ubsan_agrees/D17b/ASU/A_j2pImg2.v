From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_j2pImg2 () := KReplay.lz_vm "##D0K47Corelib4Init5Logic3and01I!sA72ex00!s@29Datatypes4list00I45stdpp9bitvector;definitions2bv00!tF,7Numbers7BinNums1N02!sD=8positive!sKI3I!uV<0!uV:q!uV>3nat00C!sE;6lengthK!se@2!sEA1C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b4DUAU6DAUImg5pseg!svn:PAEF_BLOCKK!ycA2I!v-_5Cells4cell00K!spk5!u&B1!vGm8!vG$EXTK!}D;!t;b3ASU8A_j2pImg9img_bytes!s{e9!s{'2@!s|+_!|/%!u$n;j_img!{U&!vA78eq_ind_r!#4c<bool00C46Stdlib5Lists4List7existsbI!u#`2AS:MainExport5mfact00!u{om!uz$oversC5!u=&6ZArith6BinInt1Z3add!sC<6of_nat!tbe=MainFactsAsan>!sO$mem_factsK!wIA1!{J:q01!#6q;3app!x$79app_nil_rC!~Te;!yu$!|#&!su_7InitMem:rw!{w&bC<!#31c3Tr25AsanW4AImg5asegs!#:|74True!#<k-!sB41!vMf8!vM%wf!w|23Nat!zD$!t1e:!t1%size!~6<:comparison!ui4!sL92!sLH3!#3n76!#3n$!w=85False!#>w3!sC%9!sC$_in!}T=2le!#Af=Z01!~S=pow!sa@2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition le_val (bs : list byte) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 bs.

Lemma img_bytes_length : forall A n, length (img_bytes A n) = n.
Proof. intros A n. unfold img_bytes. rewrite length_map, length_seq. reflexivity. Qed.

Section JI2.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Ltac jlen := cbn [cells_bytes cbytes]; rewrite ?app_nil_r, ?img_bytes_length.
  Ltac jimg := apply (j_img_cells en inp w V m mo J);
                 [ first [ (jlen; vm_compute; reflexivity) | (vm_compute; reflexivity) ]
                 | vm_compute; reflexivity
                 | first [ (cbn [cells_wf cell_wf]; split; [apply img_bytes_length | exact I])
                         | (cbn; repeat split; exact I) ]
                 | first [ (cbn [cells_size csize cells_bytes cbytes]; rewrite ?app_nil_r, ?img_bytes_length; reflexivity)
                         | (vm_compute; reflexivity) ]
                 | vm_compute; intro; discriminate
                 | first [ (jlen; vm_compute; intro; discriminate) | (vm_compute; intro; discriminate) ] ].

  Lemma j_amp_errno : exists errv, rw_cells psegs m RERRNO_A [C4 errv].
  Proof using J.
    let z := eval vm_compute in (le_val (img_bytes RERRNO_A 4)) in exists (Z_to_bv 64 z). jimg.
  Qed.

  Lemma j_amp_aef : (exists bs, length bs = 24%nat /\ rw_cells psegs m PAEF_BLOCK [CB 24 bs])
                    /\ (exists ext, length ext = 4096%nat /\ rw_cells psegs m PAEF_EXT [CB 4096 ext]).
  Proof using J.
    ltac2:(KReplay.run1z (kr_t_A_j2pImg2 ()) [] "#%xWp%1p%2p'2g0000S10g000KS11g000eg001Eg001hg002FS12Q!s%$g002kS13O1O1O1S14!s,%5O1S16Q16g003PS17g003kS18g004ES19g004dS1:Q15f0O2S1;g005DS1<Q!s%gg005cS1=!te%!s$MS1>O3g006BS1?g007MS1@p,1mg008]S1Ag00:2S1Bg00:RS1Cg00;\S1DQ1>f0O2g00<fS1EQ1CO1O3O4O2i202bspB0120S1FO2Q11Q!v:$Q17Q18Q19Q1;!uZV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%>>!$[\D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS1GO3Q1?Q!%_`'=FS1HQ1BQ1CQ1DQ1Gf0O2Q!%_L113extpB0121S1IO2g00>YS1JQ16Q1Fg00?3S1KQ1AQ1>O2S1LQ10!%_e&:Q15Q1LO2S1MQ1>O3S1N!tP,!sZ$!tK+>!sO$!tL,S1OO4g00@HS1P!t,,Qg00AeS1Rp,2enp,3inpp,1wp,1Vp,1mp,2mop,1J!sY$Og00C<S1S!t|$L!s+$8g00CZS1Tg00D:S1Ug00DVS1Vg00EjS1WQ1Ag00GAS1X!s1&^S1YQ1;O1S1ZO2S1[!u}$H>S1\O3g00I]S1]O3i221l!vI$2Q1S!ux$>!s+$8Q1TQ1UQ1VQ!t,$Q!t$$Q1Yf0O1O2S1^O2Q1\O3Q!sm%31n!sm$3g00J=S1_!sf$]O2S1`!st>!$1'$2S1a!su/dQ1MQ1QO6g00JWS1b!w[%!w0$5O1S1cO3S1dg00K4S1e!wy,fO6!t;@:Q15g00KRS1gQ1OO1S1hO2S1i!tS%j!tS/eQ!u0'g00LaS1kg00N1S1l!st$h!tz,0Q1Ng00OIS1mQ!x]$OeS1n!xz$PAS1o!t9$eQ!xB1Q19g00QMS1p!w;$=O2S1qQ1;O3!wW:9Q1qf0!sE&3Q1_!sE%O2!vM'Q1dQ!uz+!t+$dS1r!tL$Q1i!uI$8g00S2S1sg00SXS1tg00T>S1u!y+$TdQ1sQ1t!s+$sp-0f0g00U@S1vQ1mQ1vi241cn0112400030!s#$i251e!tc$5Q1nQ1uf0O6Q1vg00U]Q1vf0O2i261HpB2126i271x!sU$7S1wg00V<S1xg00VXS1yQ1AO2d!vJ1xQ1[g00W6g00WSS1zQ12Q!%n$$Q!s3&!s%%4!#3B'2S1{O2!vg7xQ1^Q!sC+3Q1w!s:$a!s:$d!vi5xQ1j!sB$eO?O4O4Q!#3O%IQ1KQ1HQ1GO2S1|!#3J3|O2S1}Q1GO3S1~!#3J-!#4o/!sO$!#3J,20O4Q1P!t$+21Q!#3@FHQ20!vS'|!yw'!{m/H!{m$HQ!~m$22!{P/!vD1G!~^7!sd+!~^'23!sh43Q!~I6!s_,Q1G!s`%4!~I2}Q21O6Q!~D&|Q!~<$25Q!~7&|O2S26O6!t%@!w9%gQ20O1S27O2S28!t<%9!~29Q1kQ1l!vV$7!~$0~Q1mQ21Q1nO4Q1o!sx$e!vx49Q1p!vI$=O2S2:!}l6!ve+9Q2:!}l5GO2!up+25Q!uW+9Q1r!tB$Q28!t~$!z\%yQ1H!{}-!tV%xQ22Q!{M5!tH%xQ23!{M524!{M'!tJ3xQ29!{M/O4o").
Qed.

  Lemma j_amp_stdout : stdout_file m stdout_init.
  Proof using J.
    unfold stdout_file, stdout_init. cbn [so_active so_buf so_first so_lbf_nl].
    let f := eval vm_compute in (le_val (img_bytes RSTDOUT 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDOUT + 136) 4)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), (img_bytes (RSTDOUT + 152) 80), (img_bytes RSTDOUT_BUF 1024).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|].
    split; [jimg|].
    split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros _; reflexivity.
  Qed.

  Lemma j_amp_stderr : stderr_wfile0A m.
  Proof using J.
    unfold stderr_wfile0A.
    let f := eval vm_compute in (le_val (img_bytes RSTDERR 4)) in
    let md := eval vm_compute in (le_val (img_bytes (RSTDERR + 136) 4)) in
    let e := eval vm_compute in (le_val (img_bytes (RSTDERR + 40) 8)) in
    let we := eval vm_compute in (le_val (img_bytes (RSTDERR + 32) 8)) in
    exists (Z_to_bv 64 f), (Z_to_bv 64 md), e, we, (img_bytes (RSTDERR + 152) 80).
    split; [unfold file_cells; jimg|].
    split; [vm_compute; reflexivity|]. split; [left; reflexivity| lia].
  Qed.
End JI2.
